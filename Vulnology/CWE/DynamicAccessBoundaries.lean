import Vulnology.CWE.DynamicallyManagedResource
import Vulnology.CWE.DynamicallyIdentifiedVariable
import Vulnology.CWE.ObjectAttributeUpdate
import Vulnology.Mod.ResourceNames
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.DynamicAccessExamples

def policy : AccessControl Unit := ⟨fun _ => True,fun _ => False,fun _ => True,fun _ => True⟩
def access : CodeResourceAccess Unit := ⟨policy,policy⟩

def denied : UnauthorizedAccess policy () := ⟨trivial,id,trivial⟩

def selected (name : Bool) (_ : Unit) : Prop := name = true

theorem selected_variable : ImproperControlOfDynamicallyIdentifiedVariables access selected () :=
  ⟨⟨true,rfl⟩,Or.inl denied⟩

def batch : AttributeUpdate Unit Bool Unit := ⟨True,fun _ _ => True,fun _ f _ => f = true⟩

theorem mutable_field : ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes access batch () () :=
  ⟨trivial,⟨true,false,trivial,trivial,by decide,rfl⟩,denied⟩

/-- The runtime selector can name storage with an entirely fixed lifetime. -/
theorem static_variable_storage : ImproperControlOfDynamicallyIdentifiedVariables access selected () ∧
    ¬ ImproperControlOfDynamicallyManagedCodeResources access (fun _ => False) () :=
  ⟨selected_variable,fun h => h.1⟩

theorem static_object_storage : ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes access batch () () ∧
    ¬ ImproperControlOfDynamicallyManagedCodeResources access (fun _ => False) () :=
  ⟨mutable_field,fun h => h.1⟩

def localName : ResourceNaming Unit Unit Bool Unit where
  reference := ⟨fun _ => True,fun _ n => n = true,fun _ n _ => n = true,fun _ _ => True,fun _ n _ => n = true⟩
  received _ _ := False
  constructs _ _ _ := False
  retained _ n := n = true
  identifier _ _ _ := False
  nameRestriction := ⟨⟨fun _ => True,fun _ => False,fun _ => False,fun _ => none⟩,fun _ => True⟩
  inputRestriction := ⟨⟨fun _ => True,fun _ => False,fun _ => False,fun _ => none⟩,fun _ => True⟩

theorem internally_selected : ImproperControlOfDynamicallyIdentifiedVariables access selected () ∧
    ¬ ImproperControlOfResourceIdentifiers localName () :=
  ⟨selected_variable,fun ⟨_,_,_,received,_⟩ => received⟩

def lifetime : ResourceProtocol Unit Unit Unit := ⟨fun _ _ _ => True,fun _ _ => True,fun _ _ => True⟩

theorem controlled_lifetime : ImproperControlOfDynamicallyManagedCodeResources access (fun _ => True) () ∧
    ¬ ImproperResourceControl lifetime () :=
  ⟨⟨trivial,Or.inl denied⟩,resourceInvariant_excludes_improperResourceControl lifetime
    (fun _ _ => trivial) (fun _ _ _ _ safe => safe)⟩

end CWE.DynamicAccessExamples
