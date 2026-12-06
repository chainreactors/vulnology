import Vulnology.CWE.MixedTrustStructure

namespace VulnologyTests.Proofs.MixedTrustStructure

theorem case_501_unvalidated_at_boundary : (
open CWE CWE.DataOrigin in TrustBoundaryViolation (afterValidation (fun _ : Unit => false) (fun i => i.field == 1)) ([⟨1,()⟩,⟨2,()⟩] : List (Item Nat Unit))
) :=
by decide

theorem case_501_both_endorsed_at_boundary : (
open CWE CWE.DataOrigin in ¬ TrustBoundaryViolation (afterValidation (fun _ : Unit => false) (fun i => [1,2].contains i.field)) ([⟨1,()⟩,⟨2,()⟩] : List (Item Nat Unit))
) :=
by decide

end VulnologyTests.Proofs.MixedTrustStructure
