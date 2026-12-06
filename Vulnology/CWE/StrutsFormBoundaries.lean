import Vulnology.CWE.StrutsFormNames
import Vulnology.CWE.StrutsFieldValidation
import Vulnology.CWE.StrutsFormUse
import Vulnology.CWE.StrutsActionForm
import Vulnology.CWE.StrutsValidationSwitch
import Vulnology.CWE.StrutsValidatorProperty
import Vulnology.CWE.InputValidationProperties
import Vulnology.CWE.ValidationFramework
import Vulnology.CWE.CWE561DeadCode
import Vulnology.CWE.CWE1164IrrelevantCode
import Vulnology.CWE.ResourceIdentifiers

namespace CWE.Struts.Examples

def active : Form Nat Bool Bool := ⟨0,true,[true],[true]⟩
def second : Form Nat Bool Bool := ⟨1,true,[false],[false]⟩
def forms := [active,second]
def bean : Binding Nat Bool Bool := ⟨true,[false],[active]⟩
def absent : Binding Nat Bool Bool := ⟨false,[true],[active]⟩
def uses (_ : Nat) := False
def gate : Dispatch := ⟨True,some false⟩

theorem duplicate : StrutsDuplicateValidationForms forms true :=
  ⟨active,by decide,second,by decide,by decide,rfl,rfl⟩
theorem unchecked : StrutsFormFieldWithoutValidator bean false := by simp [StrutsFormFieldWithoutValidator,bean,active]
theorem unused : StrutsUnusedValidationForm second uses := id
theorem missingForm : StrutsUnvalidatedActionForm absent := by simp [StrutsUnvalidatedActionForm,absent,active]
theorem disabled : StrutsValidatorTurnedOff gate := ⟨trivial,rfl⟩
theorem orphan : StrutsValidatorWithoutFormField bean active true := by simp [StrutsValidatorWithoutFormField,Binding.matches,bean,active]

/-- An independent check establishes the required property on the actual input. -/
def independent : InputValidation Unit := ⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => some true⟩,fun _ => True⟩
theorem validInput : ¬ ImproperInputValidation independent () :=
  correctValidation_excludes_improperInputValidation ⟨true,rfl,iff_of_true rfl trivial⟩

def properFramework := ValidationFramework.one true (some ()) (fun _ => True)
theorem properUse : ¬ ImproperUseOfValidationFramework properFramework () := by
  rw [properFramework,ValidationFramework.one_iff]
  exact fun bad => bad.2 ⟨(),rfl,trivial⟩

def identifiers : ResourceIdentifiers Unit Unit Nat Bool :=
  ⟨fun _ _ => True,fun _ _ _ => True,fun _ _ _ _ => True,fun _ _ => False⟩
theorem noUniqueDuty : ¬ UseOfMultipleResourcesWithDuplicateIdentifier identifiers () :=
  fun ⟨_,_,required,_⟩ => required

/-- Registration is executable even when no validator dispatch uses the declaration. -/
def registration : CodeExecution Unit Unit Nat := ⟨fun _ => True,fun _ _ _ => False,fun _ => True,fun _ _ => True⟩
theorem registered : ¬ DeadCode registration second.site := fun dead => dead.2 ⟨(),(),[],trivial,.nil _,trivial⟩

/-- A diagnostic of a nonexistent property is itself an observable effect. -/
def diagnostic : CodeRemoval Unit Unit Unit := ⟨fun _ => True,fun _ _ => True,fun _ _ _ => False⟩
theorem essential : ¬ IrrelevantCode diagnostic () := fun bad => (bad.2 () ()).mp trivial

end CWE.Struts.Examples
