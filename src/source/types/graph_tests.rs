use std::io::Cursor;

use super::graph::{Graph, Key, NUMBER, ONE, RESULT, ZERO};

#[test]
fn joins_siblings_and_rejects_unrelated_evidence() {
    let mut graph = Graph::new();
    graph.base("Cat", "Animal");
    graph.base("Dog", "Animal");
    let cat = graph.node();
    let dog = graph.node();
    let join = graph.node();
    graph.observed(cat, "Cat");
    graph.observed(dog, "Dog");
    graph.edge(cat, join);
    graph.edge(dog, join);
    let conflict = graph.node();
    graph.observed(conflict, "bool");
    graph.edge(dog, conflict);
    graph.solve();
    assert_eq!(graph.resolved(join), Some("Animal"));
    assert_eq!(graph.resolved(conflict), None);
    assert_eq!(graph.resolved(cat), Some("Cat"));
}

#[test]
fn requirements_travel_back_through_storage_but_do_not_narrow_incompatible_values() {
    let mut graph = Graph::new();
    graph.interface("Car", "IEngineOwner");
    let stored = graph.key(Key::Field(9, 8, 8));
    let source = graph.node();
    let read = graph.node();
    graph.edge(source, stored);
    graph.edge(stored, read);
    graph.require(read, "IEngineOwner");
    graph.observed(source, "Car");

    let ambiguous = graph.node();
    graph.edge(ambiguous, read);
    graph.observed(ambiguous, "int");
    let wrong = graph.node();
    graph.edge(ambiguous, wrong);
    graph.require(wrong, "float");

    graph.solve();
    assert_eq!(graph.resolved(source), Some("Car"));
    assert_eq!(graph.resolved(ambiguous), None);
    assert_eq!(graph.resolved(stored), Some("Car"));
    assert_eq!(graph.resolved(read), None);
}

#[test]
fn distinguished_literals_do_not_overwrite_type_evidence() {
    let mut graph = Graph::new();
    let predicate = graph.node();
    graph.require(predicate, "bool");
    graph.literal(predicate, ZERO | ONE);
    let resource = graph.node();
    graph.require(resource, "@0000000000000002");
    graph.literal(resource, ZERO);
    let invalid = graph.node();
    graph.require(invalid, "bool");
    graph.literal(invalid, NUMBER);
    graph.solve();
    assert_eq!(graph.resolved(predicate), Some("bool"));
    assert_eq!(graph.resolved(resource), Some("@0000000000000002"));
    assert_eq!(graph.resolved(invalid), None);
}

#[test]
fn resumes_independent_programs_and_propagates_through_a_slot() {
    let key = Key::Function(3, 0x12, 2, RESULT);
    let slot = Key::Slot(42, 1, 2, RESULT);
    let caller = Key::Function(4, 0x34, 0, RESULT);
    let pointer = Key::Function(3, 0x12, 2, 1);
    let mut library = Graph::new();
    let result = library.key(key);
    library.cells(result, 2);
    library.declared(result);
    library.observed(result, "Vehicle");
    let family = library.key(slot);
    library.edge(result, family);
    library.edge(family, result);
    let mut client = Graph::new();
    let family = client.key(slot);
    let result = client.key(caller);
    client.cells(result, 2);
    client.declared(result);
    client.edge(family, result);
    let arg = client.key(pointer);
    client.pointer(arg, 8);

    let mut combined = Graph::new();
    for input in [client, library] {
        let mut checkpoint = Vec::new();
        input.write_summary(&mut checkpoint).unwrap();
        combined.read_summary(Cursor::new(checkpoint)).unwrap();
    }
    combined.solve();
    let mut tsv = Vec::new();
    combined.write_database(&mut tsv).unwrap();
    let tsv = String::from_utf8(tsv).unwrap();
    assert!(tsv.contains("f\t00000003\t000012\t2\t255\tVehicle\t2\t0\n"), "{tsv}");
    assert!(tsv.contains("f\t00000004\t000034\t0\t255\tVehicle\t2\t0\n"), "{tsv}");
    assert!(tsv.contains("f\t00000003\t000012\t2\t1\t-\t0\t8\n"), "{tsv}");
}

#[test]
fn incompatible_field_widths_are_omitted_from_database() {
    let mut graph = Graph::new();
    let short = graph.key(Key::Field(42, 4, 4));
    let long = graph.key(Key::Field(42, 4, 8));
    graph.observed(short, "int");
    graph.observed(long, "Delegate");
    graph.solve();
    let mut tsv = Vec::new();
    graph.write_database(&mut tsv).unwrap();
    assert_eq!(String::from_utf8(tsv).unwrap().lines().count(), 1);
}

#[test]
fn does_not_apply_a_scratch_slot_use_to_unrelated_live_ranges() {
    let mut graph = Graph::new();
    let object_parameter = graph.node();
    let hash_parameter = graph.node();
    let scratch = graph.node();
    graph.block_backward(scratch);
    graph.address(object_parameter);
    graph.edge(object_parameter, scratch);
    graph.edge(hash_parameter, scratch);
    graph.require(hash_parameter, "HashString");
    graph.require(scratch, "HashString");
    graph.solve();
    assert_eq!(graph.resolved(object_parameter), None);
    assert_eq!(graph.resolved(hash_parameter), Some("HashString"));
}

#[test]
fn a_scalar_type_conflicts_with_direct_memory_base_use() {
    let mut graph = Graph::new();
    let node = graph.node();
    graph.address(node);
    graph.observed(node, "HashString");
    graph.solve();
    assert_eq!(graph.resolved(node), None);
}

#[test]
fn old_integer_requirements_do_not_type_hash_dispatch_keys() {
    for (version, expected) in [(3, None), (4, Some("int"))] {
        let mut graph = Graph::new();
        let evidence = format!(
            "# source type evidence v{version}\ncount\t1\nkey\t0\tf\t00000001\t000100\t1\t0\nfact\t0\t\tint\t0\t0\t0\t0\t0\t0\n"
        );
        graph.read_summary(Cursor::new(evidence)).unwrap();
        graph.solve();
        let node = graph.key(Key::Function(1, 0x100, 1, 0));
        assert_eq!(graph.resolved(node), expected);
    }
}

#[test]
fn old_numeric_projection_can_reject_signedness_without_typing_a_hash() {
    let mut graph = Graph::new();
    graph
        .read_summary(Cursor::new(
            "# source type evidence v3\ncount\t2\n\
         key\t0\tf\t00000001\t000100\t1\t0\n\
         key\t1\tf\t00000001\t000200\t1\t0\n\
         fact\t0\tuint\tint\t0\t0\t0\t0\t0\t0\n\
         fact\t1\tHashString\tint\t0\t0\t0\t0\t0\t0\n",
        ))
        .unwrap();
    graph.solve();
    let number = graph.key(Key::Function(1, 0x100, 1, 0));
    let hash = graph.key(Key::Function(1, 0x200, 1, 0));
    assert_eq!(graph.resolved(number), None);
    assert_eq!(graph.resolved(hash), Some("HashString"));
}

#[test]
fn caller_integer_projection_alone_does_not_type_a_parameter() {
    let mut graph = Graph::new();
    let returns = graph.key(Key::Function(1, 0, 2, RESULT));
    graph.declared(returns);
    let observed = graph.key(Key::Function(1, 0, 2, 0));
    let observed_and_required = graph.key(Key::Function(1, 0, 2, 1));
    graph.observed(observed, "uint");
    graph.observed(observed_and_required, "uint");
    graph.require(observed_and_required, "uint");
    graph.solve();
    let mut tsv = Vec::new();
    graph.write_database(&mut tsv).unwrap();
    let tsv = String::from_utf8(tsv).unwrap();
    assert!(!tsv.contains("f\t00000001\t000000\t2\t0\t"));
    assert!(tsv.contains("f\t00000001\t000000\t2\t1\tuint\t"));
}
