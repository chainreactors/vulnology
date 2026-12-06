import Vulnology.CWE.ClassRelations

namespace CWE

def MethodContainingAccessOfMemberFromAnotherClass {Class Method Member Site : Type}
    [DecidableEq Class] [DecidableEq Method]
    (accesses : List (ClassRelations.DataMemberAccess Class Method Member Site)) (method : Method) : Prop :=
  ∃ access ∈ accesses, access.method = method ∧ access.owner ≠ access.targetOwner

instance {Class Method Member Site : Type} [DecidableEq Class] [DecidableEq Method]
    (accesses : List (ClassRelations.DataMemberAccess Class Method Member Site)) (method : Method) :
    Decidable (MethodContainingAccessOfMemberFromAnotherClass accesses method) := by
  unfold MethodContainingAccessOfMemberFromAnotherClass
  infer_instance

end CWE
