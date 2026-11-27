use std::collections::HashMap;

use crate::roles::RoleIndex;

use super::{Index, Scope};
use crate::source::{listing::Tables, model::Model, syntax, SourceNames};

#[test]
fn removes_only_type_redundant_casts_and_safe_zero_tests() {
    let roles = RoleIndex::default();
    let names = SourceNames::default();
    let model = Model::from_parts(1, vec![], vec![], &roles, &[], &names);
    let tables = Tables::default();
    let index = Index::new(&model, &tables, &[]);
    let scope = Scope {
        receiver: None,
        types: [("predicate", "bool"), ("myString", "string"), ("wideWord", "ulong")]
            .into_iter()
            .map(|(name, ty)| (name.into(), Some(ty.into())))
            .collect(),
        declarations: HashMap::new(),
        lambda_parameters: Default::default(),
        lambda_locals: Default::default(),
    };
    for (original, expected) in [
        ("predicate != 0", "predicate"),
        ("predicate == 0", "!predicate"),
        ("myString != 0", "myString != null"),
        ("as_u32(myString) != 0", "as_u32(myString) != 0"),
        ("(ulong)wideWord", "wideWord"),
        ("(uint)wideWord", "(uint)wideWord"),
    ] {
        let mut expr = syntax::parse_expression(original).unwrap();
        index.simplify(&mut expr, &scope, &mut HashMap::new());
        assert_eq!(syntax::print_expr(&expr), expected, "{original}");
    }
}

#[test]
fn types_a_reassigned_local_only_when_each_write_agrees() {
    let roles = RoleIndex::default();
    let names = SourceNames::default();
    let model = Model::from_parts(1, vec![], vec![], &roles, &[], &names);
    let tables = Tables::default();
    let index = Index::new(&model, &tables, &[]);
    for (second, expected) in [("0", "bool"), ("Unknown()", "Value"), ("2", "Value")] {
        let mut body = syntax::parse_body(&format!(
            "Value v = default;\nif (p)\n{{\nv = true;\n}}\nelse\n{{\nv = {second};\n}}\n"
        ))
        .unwrap();
        let mut scope = Scope {
            receiver: None,
            types: HashMap::from([("v".into(), None)]),
            declarations: HashMap::from([("v".into(), 1)]),
            lambda_parameters: Default::default(),
            lambda_locals: Default::default(),
        };
        index.annotate_mutable(&mut body, &mut scope, &["v".into()].into_iter().collect(), &Default::default());
        assert!(matches!(&body[0], syntax::Stmt::Local { ty, .. } if ty == expected));
    }
}
