import Vulnology.CWE.CWE1060ServerDataAccess

namespace VulnologyTests.Proofs.CWE1060ServerDataAccess

theorem case_1060_to_1120_measure : (
open CWE in ∀ {S E M : Type} [DecidableEq S] [DecidableEq E] [DecidableEq M] (p : ServerDataAccess.Approval S M) (xs : List (ServerDataAccess.Dispatch S E M)), ExcessiveInefficientServerDataAccesses p xs ↔ ExcessiveCodeComplexity (ServerDataAccess.inefficientCount p) (fun a b => b < a) xs p.maximum
) :=
fun p xs => Iff.rfl

end VulnologyTests.Proofs.CWE1060ServerDataAccess
