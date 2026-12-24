//! The type checker's errors: for each id, the English code that is printed and the names of its arguments.
//! An id is an individual of the domain tcmsg, except those in `OUTSIDE_LIBRARY`.
use crate::report::{list, one, Value};

/// The fields of one error: `error:<code>`, then its arguments.
pub type Fields = Vec<(&'static str, Value)>;

pub struct Msg {
    pub id: &'static str,
    pub code: &'static str,
    pub args: &'static [&'static str],
}

const fn m(id: &'static str, code: &'static str, args: &'static [&'static str]) -> Msg {
    Msg { id, code, args }
}

/// Ids that the library does not have yet.
pub const OUTSIDE_LIBRARY: [&str; 8] = [
    "tcerr_act_count",
    "tcerr_law_cycle",
    "tcerr_word_not_in_grammar",
    "tcerr_end_misfit",
    "tcerr_mem_end_unresolved",
    "tcerr_mem_report_stale",
    "tcerr_mem_record_text",
    "tcerr_mem_record_no_refer",
];

/// `at` is a place inside a file or a node, such as `<file> facts[3]` or `<node>.mod[0]`.
pub const MESSAGES: &[Msg] = &[
    m("tcerr_layer_dup_member", "member_in_two_layers", &["file", "section", "member"]),
    m("tcerr_layer_forbid_section", "section_forbidden_in_layer", &["file", "section"]),
    m("tcerr_layer_dup_individual", "individual_in_two_layers", &["file", "individual"]),
    m("tcerr_m001", "axis_word_unknown", &["axis", "word"]),
    m("tcerr_m002", "base_word_unknown", &["relation", "word"]),
    m("tcerr_m003", "base_relation_without_law", &["relation"]),
    m("tcerr_m004", "domain_use_cycle", &["domain"]),
    m("tcerr_m005", "used_domain_unknown", &["domain", "used"]),
    m("tcerr_m006", "grammar_word_not_node", &["section", "word"]),
    m("tcerr_m007", "grammar_section_unknown", &["section"]),
    m("tcerr_m008", "core_individual_id_taken", &["individual"]),
    m("tcerr_m009", "runtime_word_unknown", &["word"]),
    m("tcerr_m010", "layer_individual_kind_not_single", &["file", "individual"]),
    m("tcerr_m011", "individual_kind_not_single", &["file", "individual"]),
    m("tcerr_m012", "individual_word_unknown", &["file", "individual"]),
    m("tcerr_m013", "individual_id_taken", &["file", "individual"]),
    m("tcerr_m014", "individual_id_is_node", &["file", "individual"]),
    m("tcerr_m015", "relation_stated_twice", &["file", "individual", "relation"]),
    m("tcerr_m016", "cmp_malformed", &["node", "index"]),
    m("tcerr_m017", "axis_defined_twice", &["file", "axis"]),
    m("tcerr_m018", "axis_not_on_quality", &["node"]),
    m("tcerr_m019", "derive_malformed", &["node"]),
    m("tcerr_m020", "extends_is_list", &["node"]),
    m("tcerr_m021", "gloss_not_on_top", &["node"]),
    m("tcerr_m022", "mod_is_list", &["node"]),
    m("tcerr_m023", "not_verb_and_position", &["at"]),
    m("tcerr_m024", "sometime_not_list", &["node"]),
    m("tcerr_m025", "sometime_without_change", &["node", "index"]),
    m("tcerr_m026", "sometime_not_pre_and_post", &["node", "index"]),
    m("tcerr_m027", "val_in_fact", &["at"]),
    m("tcerr_m028", "not_modifier", &["at", "word"]),
    m("tcerr_m029", "not_verb", &["at", "word"]),
    m("tcerr_m030", "atoms_not_list", &["node", "key"]),
    m("tcerr_m031", "key_needs_verbs", &["node", "key"]),
    m("tcerr_m032", "unknown_genus", &["node", "genus"]),
    m("tcerr_m033", "verb_without_difference", &["node"]),
    m("tcerr_m034", "position_unknown", &["at", "position"]),
    m("tcerr_m035", "modifier_genus_wrong", &["node"]),
    m("tcerr_m036", "not_one_end_fits_verb", &["at", "verb"]),
    m("tcerr_m037", "verb_not_occurrent", &["node"]),
    m("tcerr_m038", "derived_atom_negated", &["law"]),
    m("tcerr_m039", "node_without_formula", &["node"]),
    m("tcerr_m040", "given_law_without_check", &["law"]),
    m("tcerr_m041", "role_without_ground", &["node"]),
    m("tcerr_m042", "given_law_malformed", &["law"]),
    m("tcerr_m043", "top_node_word_forbidden", &["node"]),
    m("tcerr_m044", "role_ground_unspecific", &["node"]),
    m("tcerr_m045", "kind_fact_negated", &["at"]),
    m("tcerr_m046", "rule_law_malformed", &["law"]),
    m("tcerr_m047", "domain_word_unknown", &["file", "word"]),
    m("tcerr_m048", "axis_unknown", &["at", "axis"]),
    m("tcerr_m049", "verb_not_static_or_dynamic", &["verb"]),
    m("tcerr_m050", "domain_undeclared", &["at", "domain"]),
    m("tcerr_m051", "system_section_unknown", &["section"]),
    m("tcerr_m052", "given_law_missing", &["law"]),
    m("tcerr_m053", "domain_file_use_cycle", &["domain"]),
    m("tcerr_m054", "axis_parent_wrong", &["axis", "parent"]),
    m("tcerr_m055", "axis_value_kind_unknown", &["axis", "value"]),
    m("tcerr_m056", "axis_source_unknown", &["axis", "relation"]),
    m("tcerr_m057", "law_kinds_differ", &["grammar", "laws"]),
    m("tcerr_m058", "keywords_differ", &["section", "checker", "grammar"]),
    m("tcerr_m059", "core_individual_malformed", &["individual"]),
    m("tcerr_m060", "runtime_value_wrong", &["word", "value"]),
    m("tcerr_m061", "kind_not_node", &["file", "individual", "kind"]),
    m("tcerr_m062", "text_outside_dictionary", &["file", "path", "text"]),
    m("tcerr_m063", "anchor_not_unique", &["anchor", "nodes"]),
    m("tcerr_m064", "member_not_kind", &["file", "fact"]),
    m("tcerr_m065", "axis_not_number", &["node", "axis"]),
    m("tcerr_m066", "ranges_not_variable", &["node", "ranges"]),
    m("tcerr_m067", "with_unknown", &["node", "with"]),
    m("tcerr_m068", "derived_verb_differs", &["file", "from", "to", "verb", "derived"]),
    m("tcerr_m069", "derived_verb_without_claim", &["file", "from", "to", "verb", "via"]),
    m("tcerr_m070", "state_atom_malformed", &["verb", "key", "fact"]),
    m("tcerr_m071", "primitive_atom_malformed", &["node", "key", "fact"]),
    m("tcerr_m072", "law_atom_malformed", &["law", "part", "fact"]),
    m("tcerr_m073", "end_kind_unknown", &["node", "position", "kind"]),
    m("tcerr_m074", "law_variable_unbound", &["law", "part", "fact"]),
    m("tcerr_m075", "law_atom_arity_wrong", &["law", "part", "fact", "relation"]),
    m("tcerr_m076", "state_val_malformed", &["verb", "key", "fact"]),
    m("tcerr_m077", "count_out_of_range", &["at", "relation", "count", "kind", "expected"]),
    m("tcerr_m078", "kind_does_not_fit_verb", &["at", "position", "kind", "verb", "expected"]),
    m("tcerr_m079", "fact_malformed", &["at"]),
    m("tcerr_m080", "subject_not_individual", &["at", "subject"]),
    m("tcerr_m081", "layer_undeclared", &["file", "domain"]),
    m("tcerr_m082", "govern_target_not_node", &["law", "target"]),
    m("tcerr_m083", "quantifier_unknown", &["at", "quantifier"]),
    m("tcerr_m084", "axis_value_unknown", &["at", "axis", "value"]),
    m("tcerr_m085", "axis_value_not_number", &["at", "axis", "value"]),
    m("tcerr_m086", "axis_value_not_text", &["at", "axis", "value"]),
    m("tcerr_m087", "axis_source_unused", &["at", "axis", "relation", "verb"]),
    m("tcerr_m088", "presume_for_other_domain", &["file", "domain", "other"]),
    m("tcerr_m089", "domain_not_individual", &["file", "domain"]),
    m("tcerr_m090", "use_for_other_domain", &["file", "fact"]),
    m("tcerr_m091", "verbs_with_same_formula", &["verbs"]),
    m("tcerr_m092", "top_not_unique", &["always", "sometime"]),
    m("tcerr_m093", "law_violated", &["law", "bind"]),
    m("tcerr_act_count", "system_act_not_unique", &["relations"]),
    m("tcerr_law_cycle", "law_cycle_through_negation", &["relations"]),
    m("tcerr_word_not_in_grammar", "words_not_in_grammar", &["at", "section", "words"]),
    m("tcerr_end_misfit", "individual_does_not_fit_verb", &["at", "position", "individual", "verb", "expected"]),
    m("tcerr_mem_end_unresolved", "end_unresolved", &["at", "position", "word"]),
    m("tcerr_mem_report_stale", "reported_canon_changed", &["file", "report", "canon", "sig"]),
    m("tcerr_mem_record_text", "record_has_text", &["file", "record"]),
    m("tcerr_mem_record_no_refer", "record_without_reference", &["file", "record"]),
];

/// An argument of an error, as the value of its field.
pub trait Arg {
    fn value(&self) -> Value;
}
impl<T: Arg + ?Sized> Arg for &T {
    fn value(&self) -> Value {
        (**self).value()
    }
}
impl Arg for str {
    fn value(&self) -> Value {
        one(self)
    }
}
impl Arg for String {
    fn value(&self) -> Value {
        one(self)
    }
}
impl Arg for usize {
    fn value(&self) -> Value {
        one(self)
    }
}
impl Arg for Vec<String> {
    fn value(&self) -> Value {
        list(self)
    }
}
impl Arg for std::collections::BTreeSet<String> {
    fn value(&self) -> Value {
        list(self)
    }
}

pub fn fields(id: &str, args: &[&dyn Arg]) -> Fields {
    let m = MESSAGES.iter().find(|m| m.id == id).unwrap_or_else(|| panic!("no entry in tcmsg::MESSAGES: {id}"));
    assert_eq!(m.args.len(), args.len(), "number of arguments of {id}");
    std::iter::once(("error", one(m.code))).chain(m.args.iter().copied().zip(args.iter().map(|a| a.value()))).collect()
}
