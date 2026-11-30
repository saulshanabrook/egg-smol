use crate::{util::HashMap, *};
use core_relations::BaseValuePrinter;
use ordered_float::NotNan;
use sha2::{Digest, Sha256};
use std::collections::VecDeque;

pub struct SerializeConfig {
    // Maximumum number of functions to include in the serialized graph, any after this will be discarded
    pub max_functions: Option<usize>,
    // Maximum number of calls to include per function, any after this will be discarded
    pub max_calls_per_function: Option<usize>,
    // Whether to include temporary functions in the serialized graph
    pub include_temporary_functions: bool,
    // Root eclasses to include in the output
    pub root_eclasses: Vec<(ArcSort, Value)>,
}

/// Output of serializing an e-graph, including values that were omitted if any.
pub struct SerializeOutput {
    /// The serialized e-graph.
    pub egraph: egraph_serialize::EGraph,
    /// Functions with more calls than max_calls_per_function, so that not all values are included.
    pub truncated_functions: Vec<String>,
    /// Functions that were discarded from the output, because more functions were present than max_functions
    pub discarded_functions: Vec<String>,
}

impl SerializeOutput {
    /// Returns true if the serialization is complete and no functions were truncated or discarded.
    pub fn is_complete(&self) -> bool {
        self.truncated_functions.is_empty() && self.discarded_functions.is_empty()
    }
    /// Description of what was omitted from the e-graph
    pub fn omitted_description(&self) -> String {
        let mut msg = String::new();
        if !self.discarded_functions.is_empty() {
            msg.push_str(&format!(
                "Omitted: {}\n",
                self.discarded_functions.join(", ")
            ));
        }
        if !self.truncated_functions.is_empty() {
            msg.push_str(&format!(
                "Truncated: {}\n",
                self.truncated_functions.join(", ")
            ));
        }
        msg
    }
}

#[allow(dead_code)]
struct Serializer {
    node_ids: NodeIDs,
    result: egraph_serialize::EGraph,
    let_bindings: HashMap<egraph_serialize::ClassId, Vec<String>>,
    terms: TermDag,
    term_nodes: HashMap<TermId, egraph_serialize::NodeId>,
}

impl Serializer {
    fn term_node_parts(&mut self, term: TermId) -> (String, Vec<egraph_serialize::NodeId>) {
        match self.terms.get(term) {
            Term::Lit(lit) => (lit.to_string(), Vec::new()),
            Term::Var(name) => (name.clone(), Vec::new()),
            Term::App(head, args) => {
                let head = head.clone();
                let args = args.clone();
                let children = args
                    .into_iter()
                    .map(|arg| self.serialize_subterm(arg))
                    .collect();
                (head, children)
            }
        }
    }

    fn serialize_subterm(&mut self, term: TermId) -> egraph_serialize::NodeId {
        if let Some(node) = self.term_nodes.get(&term) {
            return node.clone();
        }

        let (op, children) = self.term_node_parts(term);
        let (kind, typ) = match self.terms.get(term) {
            Term::Lit(lit) => (b'l', Some(sort::literal_sort(lit).name().to_owned())),
            Term::Var(_) => (b'v', None),
            Term::App(..) => (b'a', None),
        };

        // Encode the term shape independently of arena insertion order. Child IDs
        // have a fixed length, and length-prefixing the op preserves its boundary.
        let mut hash = Sha256::new();
        hash.update([kind]);
        let key_op = match self.terms.get(term) {
            // TermDag's float equality treats both signed zeros as the same term.
            Term::Lit(Literal::Float(value)) if value.0 == 0.0 => "0.0",
            _ => &op,
        };
        hash.update((key_op.len() as u64).to_be_bytes());
        hash.update(key_op.as_bytes());
        for child in &children {
            hash.update(child.as_ref().as_bytes());
        }
        let digest = hash.finalize();
        let node_id: egraph_serialize::NodeId = format!("term-{digest:x}").into();
        let class_id: egraph_serialize::ClassId = format!("term:{digest:x}").into();
        self.result.add_node(
            node_id.clone(),
            egraph_serialize::Node {
                op,
                children,
                eclass: class_id.clone(),
                cost: NotNan::new(1.0).unwrap(),
                subsumed: false,
            },
        );
        self.result.class_data.insert(
            class_id,
            egraph_serialize::ClassData {
                typ,
                extra: Default::default(),
            },
        );
        self.term_nodes.insert(term, node_id.clone());
        node_id
    }
}

/// Default is used for exporting JSON and will output all nodes.
impl Default for SerializeConfig {
    fn default() -> Self {
        SerializeConfig {
            max_functions: None,
            max_calls_per_function: None,
            include_temporary_functions: false,
            root_eclasses: vec![],
        }
    }
}

/// A node in the serialized egraph.
#[derive(PartialEq, Debug, Clone)]
pub enum SerializedNode {
    /// A user defined function call.
    Function {
        /// The name of the function.
        name: String,
        /// The offset of the index in the table.
        /// This can be resolved to the output and input values with table.get_index(offset, true).
        offset: usize,
    },
    /// A primitive value.
    Primitive(Value),
    /// A reconstructed subterm without a corresponding runtime value.
    Term(String),
    /// A dummy node used to represent omitted nodes.
    Dummy(Value),
    /// A node that was split into multiple e-classes.
    Split(Box<SerializedNode>),
}

impl SerializedNode {
    /// Returns true if the node is a primitive value or a subterm of one.
    pub fn is_primitive(&self) -> bool {
        match self {
            SerializedNode::Primitive(_) | SerializedNode::Term(_) => true,
            SerializedNode::Split(node) => node.is_primitive(),
            _ => false,
        }
    }
}

impl EGraph {
    /// Serialize the egraph into a format that can be read by the egraph-serialize crate.
    ///
    /// There are multiple different semantically valid ways to do this. This is how this implementation does it:
    ///
    /// For node costs:
    /// - Primitives: 1.0
    /// - Function without costs: 1.0
    /// - Function with costs: the cost
    /// - Omitted nodes: infinite
    ///
    /// For node IDs:
    /// - Functions: Function name + hash of input values
    /// - Args which are eq sorts: Choose one ID from the e-class, distribute roughly evenly.
    /// - Args and outputs values which are primitives: Sort name + hash of value
    /// - Reconstructed primitive subterms: a structural digest
    ///
    /// For e-classes IDs:
    /// - tag and value of canonicalized value
    ///
    /// This is to achieve the following properties:
    /// - Equivalent primitive values will show up once in the e-graph.
    /// - Functions which return primitive values will be added to the e-class of that value.
    /// - Nodes will have consistant IDs throughout execution of e-graph (used for animating changes in the visualization)
    /// - Edges in the visualization will be well distributed (used for animating changes in the visualization)
    ///   (Note that this will be changed in `<https://github.com/egraphs-good/egglog/pull/158>` so that edges point to exact nodes instead of looking up the e-class)
    pub fn serialize(&self, config: SerializeConfig) -> SerializeOutput {
        let mut truncated_functions = Vec::new();
        let mut discarded_functions = Vec::new();
        let max_calls_per_function = config.max_calls_per_function.unwrap_or(usize::MAX);
        let max_functions = config.max_functions.unwrap_or(usize::MAX);
        let mut all_calls: Vec<(
            &Function,
            Vec<Value>, // inputs
            Value,      // output
            bool,       // is subsumed
            egraph_serialize::ClassId,
            egraph_serialize::NodeId,
        )> = Vec::new();
        let mut functions_kept = 0usize;
        let mut let_bindings = HashMap::default();
        for (name, function) in self.functions.iter() {
            if functions_kept >= max_functions {
                discarded_functions.push(name.clone());
                continue;
            }
            let mut rows = 0;
            self.backend.for_each_while(function.backend_id, |row| {
                if rows >= max_calls_per_function {
                    truncated_functions.push(name.clone());
                    return false;
                }
                let (out, inps) = row.vals.split_last().unwrap();
                let class_id = self.value_to_class_id(&function.func_type.output, *out);
                if function.decl.internal_let {
                    let_bindings
                        .entry(class_id.clone())
                        .or_insert_with(Vec::new)
                        .push(name.clone());
                } else {
                    all_calls.push((
                        function,
                        inps.to_vec(),
                        *out,
                        row.subsumed,
                        class_id,
                        self.to_node_id(
                            None,
                            SerializedNode::Function {
                                name: name.clone(),
                                offset: rows,
                            },
                        ),
                    ));
                    rows += 1;
                }
                true
            });
            if rows != 0 {
                functions_kept += 1;
            }
        }

        // Then create a mapping from each canonical e-class ID to the set of node IDs in that e-class
        // Note that this is only for e-classes, primitives have e-classes equal to their node ID
        // This is for when we need to find what node ID to use for an edge to an e-class, we can rotate them evenly
        // amoung all possible options.
        let node_ids: NodeIDs = all_calls.iter().fold(
            HashMap::default(),
            |mut acc, (func, _input, _output, _subsumed, class_id, node_id)| {
                if func.func_type.output.is_eq_sort() {
                    acc.entry(class_id.clone())
                        .or_default()
                        .push_back(node_id.clone());
                }
                acc
            },
        );

        let mut serializer = Serializer {
            node_ids,
            result: egraph_serialize::EGraph::default(),
            let_bindings,
            terms: TermDag::default(),
            term_nodes: HashMap::default(),
        };

        for (func, input, output, subsumed, class_id, node_id) in all_calls {
            self.serialize_value(&mut serializer, &func.func_type.output, output, &class_id);

            assert_eq!(input.len(), func.func_type.input.len());
            let children: Vec<_> = input
                .iter()
                .zip(&func.func_type.input)
                .map(|(&v, sort)| {
                    self.serialize_value(&mut serializer, sort, v, &self.value_to_class_id(sort, v))
                })
                .collect();
            serializer.result.nodes.insert(
                node_id,
                egraph_serialize::Node {
                    op: func.decl.name.to_string(),
                    eclass: class_id.clone(),
                    cost: NotNan::new(func.decl.cost.unwrap_or(1) as f64).unwrap(),
                    children,
                    subsumed,
                },
            );
        }

        serializer.result.root_eclasses = config
            .root_eclasses
            .iter()
            .map(|(sort, v)| self.value_to_class_id(sort, *v))
            .collect();
        SerializeOutput {
            egraph: serializer.result,
            truncated_functions,
            discarded_functions,
        }
    }

    /// Gets the serialized class ID for a value.
    pub fn value_to_class_id(&self, sort: &ArcSort, value: Value) -> egraph_serialize::ClassId {
        // Canonicalize the value first so that we always use the canonical e-class ID
        let value = self
            .backend
            .get_canon_repr(value, sort.column_ty(&self.backend));
        use numeric_id::NumericId;
        // `value.rep()` is numeric and never contains '-', so the sort tag and the
        // value are recovered by splitting on the *last* '-' (see `class_id_to_value`).
        // This keeps class IDs unambiguous even when the sort name contains '-'.
        format!("{}-{}", sort.name(), value.rep()).into()
    }

    /// Gets the value for a serialized runtime class ID.
    /// Reconstructed subterms have no runtime value and cannot be decoded here.
    pub fn class_id_to_value(&self, eclass_id: &egraph_serialize::ClassId) -> Value {
        let s = eclass_id.to_string();
        let (_tag, bits) = s.rsplit_once('-').unwrap();
        Value::new_const(bits.parse().unwrap())
    }

    /// Gets the node ID for a serialized node.
    pub fn to_node_id(
        &self,
        sort: Option<&ArcSort>,
        node: SerializedNode,
    ) -> egraph_serialize::NodeId {
        match node {
            SerializedNode::Function { name, offset } => {
                assert!(sort.is_none());
                format!("function-{offset}-{name}").into()
            }
            SerializedNode::Primitive(value) => {
                format!("primitive-{}", self.value_to_class_id(sort.unwrap(), value)).into()
            }
            SerializedNode::Term(digest) => format!("term-{digest}").into(),
            SerializedNode::Dummy(value) => {
                format!("dummy-{}", self.value_to_class_id(sort.unwrap(), value)).into()
            }
            SerializedNode::Split(node) => format!("split-{}", self.to_node_id(sort, *node)).into(),
        }
    }

    /// Gets the serialized node for the node ID.
    pub fn from_node_id(&self, node_id: &egraph_serialize::NodeId) -> SerializedNode {
        let node_id = node_id.to_string();
        let (tag, rest) = node_id.split_once('-').unwrap();
        match tag {
            "function" => {
                let (offset, name) = rest.split_once('-').unwrap();
                SerializedNode::Function {
                    name: name.into(),
                    offset: offset.parse().unwrap(),
                }
            }
            "primitive" => {
                let class_id: egraph_serialize::ClassId = rest.into();
                SerializedNode::Primitive(self.class_id_to_value(&class_id))
            }
            "term" => SerializedNode::Term(rest.to_owned()),
            "dummy" => {
                let class_id: egraph_serialize::ClassId = rest.into();
                SerializedNode::Dummy(self.class_id_to_value(&class_id))
            }
            "split" => {
                // split_classes adds an offset, while to_node_id omits it.
                let inner = rest
                    .split_once('-')
                    .filter(|(offset, _)| offset.parse::<usize>().is_ok())
                    .map_or(rest, |(_, inner)| inner);
                let node_id: egraph_serialize::NodeId = inner.into();
                SerializedNode::Split(Box::new(self.from_node_id(&node_id)))
            }
            _ => std::panic::panic_any(format!("Unknown node ID: {tag}-{rest}")),
        }
    }

    /// Serialize the value and return the node ID
    /// If this is a primitive value, we will add the node to the data, but if it is an eclass, we will not
    /// When this is called on the output of a node, we only use the e-class to know which e-class its a part of
    /// When this is called on an input of a node, we only use the node ID to know which node to point to.
    fn serialize_value(
        &self,
        serializer: &mut Serializer,
        sort: &ArcSort,
        value: Value,
        class_id: &egraph_serialize::ClassId,
    ) -> egraph_serialize::NodeId {
        let node_id = if sort.is_eq_sort() {
            let node_ids = serializer
                .node_ids
                .entry(class_id.clone())
                .or_insert_with(|| {
                    // If we don't find node IDs for this class, it means that all nodes for it were omitted due to size constraints
                    // In this case, add a dummy node in this class to represent the missing nodes
                    let node_id = self.to_node_id(Some(sort), SerializedNode::Dummy(value));
                    serializer.result.nodes.insert(
                        node_id.clone(),
                        egraph_serialize::Node {
                            op: "[...]".to_string(),
                            eclass: class_id.clone(),
                            cost: NotNan::new(f64::INFINITY).unwrap(),
                            children: vec![],
                            subsumed: false,
                        },
                    );
                    VecDeque::from(vec![node_id])
                });
            node_ids.rotate_left(1);
            node_ids.front().unwrap().clone()
        } else {
            let node_id = self.to_node_id(Some(sort), SerializedNode::Primitive(value));
            let is_container = sort.is_container_sort();
            // A base value's children and label are independent of its callers.
            if is_container || !serializer.result.nodes.contains_key(&node_id) {
                let container_values = self.backend.container_values();
                let base_values = self.backend.base_values();
                let term = if is_container {
                    None
                } else {
                    sort.try_reconstruct_termdag_base(base_values, value, &mut serializer.terms)
                };
                let (op, children) = if let Some(term) = term {
                    serializer.term_node_parts(term)
                } else {
                    let children = sort
                        .inner_values(container_values, value)
                        .into_iter()
                        .map(|(s, v)| {
                            self.serialize_value(serializer, &s, v, &self.value_to_class_id(&s, v))
                        })
                        .collect();
                    let op = if is_container {
                        sort.serialized_name(container_values, value)
                    } else {
                        let formatted_val = BaseValuePrinter {
                            base: base_values,
                            ty: base_values.get_ty_by_id(sort.value_type().unwrap()),
                            val: value,
                        };
                        format!("{formatted_val:?}")
                    };
                    (op, children)
                };
                serializer.result.nodes.insert(
                    node_id.clone(),
                    egraph_serialize::Node {
                        op,
                        eclass: class_id.clone(),
                        cost: NotNan::new(1.0).unwrap(),
                        children,
                        subsumed: false,
                    },
                );
            };
            node_id
        };
        #[allow(clippy::disallowed_types)]
        let mut extra = std::collections::HashMap::default();
        if let Some(let_bindings) = serializer.let_bindings.get(class_id)
            && !let_bindings.is_empty()
        {
            extra.insert("let".to_string(), let_bindings.join(", "));
        }
        serializer.result.class_data.insert(
            class_id.clone(),
            egraph_serialize::ClassData {
                typ: Some(sort.name().to_string()),
                extra,
            },
        );
        node_id
    }
}

type NodeIDs = HashMap<egraph_serialize::ClassId, VecDeque<egraph_serialize::NodeId>>;
