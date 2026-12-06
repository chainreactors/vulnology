import VulnologyExamples.AttackSurfaceExamples

namespace VulnologyTests.Proofs.AttackSurfaceExamples

theorem case_1125_weighted_exposure_exceeds : (
CWE.ExcessiveAttackSurface CWE.AttackSurface.Examples.approval CWE.AttackSurface.Examples.external
) :=
by decide

theorem case_1125_at_limit_with_disabled_and_internal_rows : (
CWE.CodeComplexityWithinLimit (CWE.AttackSurface.measure CWE.AttackSurface.Examples.approval) (fun (actual limit : Nat) => limit < actual) CWE.AttackSurface.Examples.atLimit 3
) :=
by decide

theorem case_1125_unknown_reachability_is_not_internal : (
CWE.AttackSurface.measure CWE.AttackSurface.Examples.approval CWE.AttackSurface.Examples.unknown = .error (.unknownReachability 1)
) :=
rfl

theorem case_1125_missing_weight_is_not_zero : (
CWE.AttackSurface.measure CWE.AttackSurface.Examples.approval CWE.AttackSurface.Examples.unweighted = .error (.missingWeight 99)
) :=
rfl

theorem case_1125_ambiguous_weight_fails : (
CWE.AttackSurface.measure CWE.AttackSurface.Examples.ambiguous CWE.AttackSurface.Examples.external = .error (.ambiguousWeight 10)
) :=
rfl

theorem case_1125_reject_duplicate_identity : (
CWE.AttackSurface.measure CWE.AttackSurface.Examples.approval CWE.AttackSurface.Examples.duplicate = .error (.duplicateInterface 1)
) :=
rfl

end VulnologyTests.Proofs.AttackSurfaceExamples
