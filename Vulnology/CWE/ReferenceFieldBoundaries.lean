import Vulnology.CWE.PublicFinalArray
import Vulnology.CWE.SharedMutableField
import Vulnology.CWE.CWE732CriticalResourcePermissions
import Vulnology.CWE.AssumedImmutableData

namespace CWE.ReferenceFieldExamples

def array : ReferenceField Unit Unit Unit Bool :=
  ⟨⟨(),true,true⟩,some .publicAccess,true,some (),fun _ => false,fun _ _ => some true⟩

def permitted : CriticalPermissions Unit Unit Unit Unit :=
  ⟨⟨fun _ => True,fun _ => True,fun _ => (),fun _ => .installation,
    fun _ _ _ _ => True,fun _ _ _ _ => True⟩,fun _ => True,fun _ => True⟩

theorem intentional_grant : ArrayDeclaredPublicFinalAndStatic array ∧ ¬ IncorrectCriticalResourcePermissions permitted () :=
  ⟨⟨rfl,⟨rfl,rfl⟩,rfl⟩,intendedGrants_exclude_criticalPermissionFailure (fun _ _ _ => trivial)⟩

def changing : AssumedConstant Unit Bool := ⟨False,false,fun _ => True⟩

theorem expected_mutation : PublicStaticFinalFieldReferencesMutableObject array ∧
    ¬ ModificationOfAssumedImmutableData changing True (array.after ()) :=
  ⟨⟨Or.inl rfl,⟨rfl,rfl⟩,(),rfl,(),true,rfl,Bool.noConfusion⟩,fun h => h.2.1⟩

end CWE.ReferenceFieldExamples
