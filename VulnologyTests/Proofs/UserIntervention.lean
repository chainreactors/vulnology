import Vulnology.CWE.UserIntervention

namespace VulnologyTests.Proofs.UserIntervention

theorem case_356_consultation_boundaries : (
open CWE in let e : HumanAuthorization Nat Nat := ⟨1, [2], 7, true, true, some 4, []⟩
    MissingUserInteraction e ∧
    ¬ MissingUserInteraction { e with decisions := [⟨2, 7, 3, true⟩] } ∧
    ¬ MissingUserInteraction { e with proceededAt := none, decisions := [⟨1, 7, 3, false⟩] } ∧
    ¬ MissingUserInteraction { e with decisions := [⟨1, 7, 3, false⟩] } ∧
    MissingUserInteraction { e with decisions := [⟨1, 7, 4, true⟩, ⟨2, 8, 1, true⟩, ⟨3, 7, 1, true⟩] } ∧
    ¬ MissingUserInteraction { e with requiresHuman := false } ∧
    ¬ MissingUserInteraction { e with securityCritical := false }
) :=
CWE.consultation_boundaries

theorem case_357_warning_boundaries : (
open CWE in let e : OperationWarning Bool := ⟨true, some false, id⟩
    InsufficientUIWarning e ∧ ¬ InsufficientUIWarning { e with presented := some true } ∧
    ¬ InsufficientUIWarning { e with presented := none } ∧
    ¬ InsufficientUIWarning { e with dangerousOrSensitive := false }
) :=
CWE.warning_boundaries

end VulnologyTests.Proofs.UserIntervention
