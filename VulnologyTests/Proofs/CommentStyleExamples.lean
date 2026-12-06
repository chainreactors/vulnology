import VulnologyExamples.CommentStyleExamples

namespace VulnologyTests.Proofs.CommentStyleExamples

theorem case_1113_prefix_applies_within_an_allowed_form : (
CWE.Conventions.CommentStyle.Source.mismatches CWE.Conventions.CommentStyle.Examples.policy CWE.Conventions.CommentStyle.Examples.report CWE.Conventions.CommentStyle.Examples.file = .ok [0]
) :=
rfl

theorem case_1113_malformed_span_is_not_no_violation : (
CWE.Conventions.CommentStyle.Source.mismatches CWE.Conventions.CommentStyle.Examples.policy CWE.Conventions.CommentStyle.Examples.invalidReport CWE.Conventions.CommentStyle.Examples.file = .error (.invalidComment 0)
) :=
rfl

theorem case_1113_unknown_policy_form_is_rejected : (
(CWE.Conventions.CommentStyle.Source.Policy.approved { CWE.Conventions.CommentStyle.Examples.policy with allowed := ["unknown"] } CWE.Conventions.CommentStyle.Examples.file).toOption.isNone = true
) :=
rfl

theorem case_1113_duplicate_policy_form_is_rejected : (
(CWE.Conventions.CommentStyle.Source.Policy.approved { CWE.Conventions.CommentStyle.Examples.policy with allowed := ["line", "line"] } CWE.Conventions.CommentStyle.Examples.file).toOption.isNone = true
) :=
rfl

end VulnologyTests.Proofs.CommentStyleExamples
