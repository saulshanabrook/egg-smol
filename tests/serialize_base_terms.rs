use std::any::{Any, TypeId};
use std::collections::BTreeSet;
use std::sync::Arc;

use egglog::ast::Literal;
use egglog::prelude::{BaseSort, add_base_sort};
use egglog::sort::{ColumnTy, Sort};
use egglog::{
    EGraph, SerializeConfig, SerializedNode, TermDag, TermId, Value, add_primitive, span,
};
use egglog_core_relations::BaseValues;
use egraph_serialize::{EGraph as SerializedGraph, NodeId};

fn as_expr(graph: &SerializedGraph, id: &NodeId) -> String {
    let node = &graph[id];
    if node.children.is_empty() {
        return node.op.clone();
    }
    let args = node
        .children
        .iter()
        .map(|child| as_expr(graph, child))
        .collect::<Vec<_>>();
    format!("({} {})", node.op, args.join(" "))
}

#[test]
fn compound_base_values_use_shared_terms_and_keep_runtime_ids() {
    const PROGRAM: &str = r#"
        (sort Rationals (Vec BigRat))
        (datatype Output (Use BigInt BigRat Rationals))
        (let $int (from-string "-1234567890123456789012345"))
        (let $first (bigrat $int (bigint 7)))
        (let $second (bigrat (bigint 2) (bigint 7)))
    "#;
    let mut egraph = EGraph::default();
    egraph
        .parse_and_run_program(
            None,
            &format!("{PROGRAM}(Use $int $first (vec-of $second $first))"),
        )
        .unwrap();
    let expr = egraph.parser.get_expr_from_string(None, "$first").unwrap();
    let (sort, value) = egraph.eval_expr(&expr).unwrap();
    let class_id = egraph.value_to_class_id(&sort, value);
    let rat_id = egraph.to_node_id(Some(&sort), SerializedNode::Primitive(value));
    let mut graph = egraph
        .serialize(SerializeConfig {
            root_eclasses: vec![(sort.clone(), value)],
            ..Default::default()
        })
        .egraph;

    assert_eq!(graph.root_eclasses, std::slice::from_ref(&class_id));
    assert_eq!(egraph.class_id_to_value(&class_id), value);
    assert_eq!(
        egraph.from_node_id(&rat_id),
        SerializedNode::Primitive(value)
    );
    assert_eq!(graph[&rat_id].eclass, class_id);
    assert_eq!(graph[&rat_id].cost.into_inner(), 1.0);
    assert_eq!(graph.class_data[&class_id].typ.as_deref(), Some("BigRat"));
    assert!(graph.class_data[&class_id].extra["let"].contains("$first"));

    let call = graph.nodes.values().find(|node| node.op == "Use").unwrap();
    let [int, rat, vec] = call.children.as_slice() else {
        panic!("expected three arguments");
    };
    assert_eq!(rat, &rat_id);
    let [second, first] = graph[vec].children.as_slice() else {
        panic!("expected two vector elements");
    };
    assert_eq!(first, rat);
    let [numerator, denominator] = graph[rat].children.as_slice() else {
        panic!("expected a numerator and denominator");
    };
    assert_eq!(graph[second].children[1], *denominator);
    assert_ne!(numerator, int);
    assert_eq!(as_expr(&graph, numerator), as_expr(&graph, int));
    assert_eq!(graph.class_data[&graph[denominator].eclass].typ, None);
    let denominator_string = &graph[denominator].children[0];
    assert_eq!(
        graph.class_data[&graph[denominator_string].eclass]
            .typ
            .as_deref(),
        Some("String")
    );

    assert_eq!(
        as_expr(&graph, int),
        r#"(from-string "-1234567890123456789012345")"#
    );
    let reconstructed = as_expr(&graph, rat);
    assert_eq!(
        reconstructed,
        r#"(bigrat (from-string "-1234567890123456789012345") (from-string "7"))"#
    );
    let expr = egraph
        .parser
        .get_expr_from_string(None, &reconstructed)
        .unwrap();
    assert_eq!(egraph.eval_expr(&expr).unwrap().1, value);

    let synthetic_ids = |egraph: &EGraph, graph: &SerializedGraph| {
        graph
            .nodes
            .keys()
            .filter_map(|id| {
                let node = egraph.from_node_id(id);
                if matches!(node, SerializedNode::Term(_)) {
                    assert_eq!(egraph.to_node_id(None, node.clone()), *id);
                    let split = SerializedNode::Split(Box::new(node));
                    assert_eq!(
                        egraph.from_node_id(&egraph.to_node_id(None, split.clone())),
                        split
                    );
                    assert_eq!(egraph.from_node_id(&format!("split-0-{id}").into()), split);
                    Some(id.clone())
                } else {
                    None
                }
            })
            .collect::<BTreeSet<_>>()
    };
    let mut reverse = EGraph::default();
    reverse
        .parse_and_run_program(
            None,
            &format!("{PROGRAM}(Use $int $second (vec-of $first $second))"),
        )
        .unwrap();
    let reversed = reverse.serialize(SerializeConfig::default()).egraph;
    assert_eq!(
        synthetic_ids(&egraph, &graph),
        synthetic_ids(&reverse, &reversed)
    );

    graph.split_classes(|id, _| egraph.from_node_id(id).is_primitive());
    graph.inline_leaves();
    #[cfg(feature = "serde")]
    {
        let json = serde_json::to_string(&graph).unwrap();
        let decoded: SerializedGraph = serde_json::from_str(&json).unwrap();
        assert_eq!(decoded.nodes, graph.nodes);
    }
}

#[test]
fn literal_base_values_remain_parseable_leaves() {
    let mut egraph = EGraph::default();
    egraph
        .parse_and_run_program(
            None,
            r#"
            (datatype Output (Use i64 f64 f64 f64 f64 String bool Unit))
            (Use -32 NaN inf -inf -0.0 "a\"b\\c
d" true ())
            "#,
        )
        .unwrap();
    let graph = egraph.serialize(SerializeConfig::default()).egraph;
    let call = graph.nodes.values().find(|node| node.op == "Use").unwrap();
    let expected = [
        "-32",
        "NaN",
        "inf",
        "-inf",
        "-0.0",
        "\"a\\\"b\\\\c\nd\"",
        "true",
        "()",
    ];
    for (child, text) in call.children.iter().zip(expected) {
        let node = &graph[child];
        assert!(node.children.is_empty());
        assert_eq!(node.op, text);
        let expr = egraph.parser.get_expr_from_string(None, &node.op).unwrap();
        let (_, value) = egraph.eval_expr(&expr).unwrap();
        assert_eq!(egraph.from_node_id(child), SerializedNode::Primitive(value));
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Wrapped(i64);

impl egglog::BaseValue for Wrapped {}

#[derive(Debug)]
struct WrappedSort;

impl BaseSort for WrappedSort {
    type Base = Wrapped;

    fn name(&self) -> &str {
        "Wrapped"
    }

    fn register_primitives(&self, egraph: &mut EGraph) {
        add_primitive!(
            egraph,
            "wrapped" = |value: i64| -> Wrapped { Wrapped(value) }
        );
    }

    fn reconstruct_termdag(
        &self,
        values: &BaseValues,
        value: Value,
        terms: &mut TermDag,
    ) -> TermId {
        let Wrapped(value) = values.unwrap(value);
        let arg = terms.lit(Literal::Int(value));
        terms.app("wrapped".into(), vec![arg])
    }
}

#[derive(Debug)]
struct DirectSort;

impl Sort for DirectSort {
    fn name(&self) -> &str {
        "Direct"
    }

    fn column_ty(&self, backend: &egglog_bridge::EGraph) -> ColumnTy {
        ColumnTy::Base(backend.base_values().get_ty::<String>())
    }

    fn register_type(&self, backend: &mut egglog_bridge::EGraph) {
        backend.base_values_mut().register_type::<String>();
    }

    fn as_arc_any(self: Arc<Self>) -> Arc<dyn Any + Send + Sync> {
        self
    }

    fn value_type(&self) -> Option<TypeId> {
        Some(TypeId::of::<String>())
    }

    fn register_primitives(self: Arc<Self>, egraph: &mut EGraph) {
        add_primitive!(
            egraph,
            "direct-value" = || -> String { "opaque".to_owned() }
        );
    }
}

#[test]
fn user_base_sorts_reconstruct_and_direct_sorts_can_keep_debug_labels() {
    let mut egraph = EGraph::default();
    add_base_sort(&mut egraph, WrappedSort, span!()).unwrap();
    egraph.add_sort(DirectSort, span!()).unwrap();
    egraph
        .parse_and_run_program(
            None,
            "(datatype Output (Use Wrapped Direct)) (Use (wrapped 42) (direct-value))",
        )
        .unwrap();

    let graph = egraph.serialize(SerializeConfig::default()).egraph;
    let call = graph.nodes.values().find(|node| node.op == "Use").unwrap();
    assert_eq!(as_expr(&graph, &call.children[0]), "(wrapped 42)");
    let direct = &graph[&call.children[1]];
    assert_eq!(direct.op, "\"opaque\"");
    assert!(direct.children.is_empty());
}
