import VulnologyExamples.ServerDataAccessExamples

namespace VulnologyTests.Proofs.ServerDataAccessExamples

theorem case_1060_distinct_repeated_dispatches_count : (
CWE.ServerDataAccess.inefficientCount CWE.ServerDataAccess.Examples.approval CWE.ServerDataAccess.Examples.sameSiteVisits = .ok 3 ∧ CWE.ExcessiveInefficientServerDataAccesses CWE.ServerDataAccess.Examples.approval CWE.ServerDataAccess.Examples.sameSiteVisits
) :=
by exact ⟨rfl, by decide⟩

theorem case_1060_equals_limit_with_efficient_query : (
CWE.CodeComplexityWithinLimit (CWE.ServerDataAccess.inefficientCount CWE.ServerDataAccess.Examples.approval) (fun (actual limit : Nat) => limit < actual) CWE.ServerDataAccess.Examples.exactlyLimit 2
) :=
by decide

theorem case_1060_other_scopes_do_not_require_method_approval : (
CWE.ServerDataAccess.inefficientCount CWE.ServerDataAccess.Examples.approval CWE.ServerDataAccess.Examples.outside = .ok 0
) :=
rfl

theorem case_1060_duplicate_event_rejected : (
CWE.ServerDataAccess.inefficientCount CWE.ServerDataAccess.Examples.approval CWE.ServerDataAccess.Examples.repeated = .error (.duplicateDispatch 0)
) :=
rfl

theorem case_1060_first_unclassified_method_retained : (
CWE.ServerDataAccess.inefficientCount CWE.ServerDataAccess.Examples.approval CWE.ServerDataAccess.Examples.unknown = .error (.unknownMethod 99)
) :=
rfl

theorem case_1060_duplicate_approved_method_is_ambiguous : (
CWE.ServerDataAccess.inefficientCount CWE.ServerDataAccess.Examples.ambiguous CWE.ServerDataAccess.Examples.sameSiteVisits = .error (.ambiguousMethod 10)
) :=
rfl

theorem case_1060_unclassified_query_cannot_establish_compliance : (
¬ CWE.CodeComplexityWithinLimit (CWE.ServerDataAccess.inefficientCount CWE.ServerDataAccess.Examples.approval) (fun (actual limit : Nat) => limit < actual) CWE.ServerDataAccess.Examples.unknown 2
) :=
by decide

end VulnologyTests.Proofs.ServerDataAccessExamples
