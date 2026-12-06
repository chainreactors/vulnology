import Vulnology.CWE.XmlReferenceParents
import Vulnology.CWE.XmlReferenceConsequences
import Vulnology.CWE.DtdEntityRestriction
import Vulnology.CWE.IntermediaryOrigin

namespace CWE.XmlReferences.Examples

def embedded : Observation := ⟨false,none,true,true,some .other,some .other,.document .other,false,[.approved]⟩
def possible : Observation := ⟨true,some .other,false,false,none,none,.completion,true,[.approved]⟩

theorem entity_inputs : embedded.entity ∧ ¬ embedded.dtd ∧
    ¬ ({embedded with output := .completion}).entity ∧
    ¬ ({embedded with used := some .approved}).entity ∧
    ¬ ({embedded with output := .document .approved}).entity ∧
    ¬ ({embedded with intended := [.other]}).entity ∧
    ¬ ({embedded with appropriate := true}).entity := by decide

theorem dtd_inputs : possible.dtd ∧ ¬ possible.entity ∧ ¬ ({possible with dtdAdmission := none}).dtd ∧
    ¬ ({possible with intended := [.other]}).dtd := by decide

theorem controlled_uri_boundary : embedded.entity ∧ ¬ ExternallyControlledReferenceToAnotherSphere
    (⟨embedded.model.names,fun _ _ => False⟩ : ControlledReference Unit Unit Target) () := by
  refine ⟨entity_inputs.1,?_⟩
  rintro ⟨_,_,_,_,controls,_⟩
  exact controls

theorem no_use_boundary : possible.dtd ∧ ¬ IncorrectlyResolvedReference possible.model.names () := by
  refine ⟨dtd_inputs.1,?_⟩
  rintro ⟨_,_,_,supplied,_⟩
  cases supplied

def policy : FunctionalityPolicy Unit Target := ⟨fun _ => True,fun _ _ => some false⟩

theorem no_incorporation_boundary : possible.dtd ∧ ¬ InclusionOfFunctionalityFromUntrustedControlSphere
    (⟨(),Target.other,False⟩ : ComponentInclusion Unit Target) policy :=
  ⟨dtd_inputs.1,fun purported => purported.1⟩

def bounded : DtdAdmission Unit Unit := ⟨fun _ => True,fun _ => True,fun _ _ => True,
  fun _ n => n = 0,fun _ _ _ => True⟩

theorem no_effect_or_recursion : possible.dtd ∧
    (∀ k, ¬ subsequent possible.model () (fun _ _ _ => False) k) ∧
    ¬ ImproperRestrictionOfRecursiveEntityReferences bounded () :=
  ⟨dtd_inputs.1,fun k => no_subsequent _ k (fun _ => id),DtdAdmission.no_recursive_definitions (fun _ _ _ h => h)⟩

def client : Intermediary Unit Unit Unit Unit := ⟨fun _ _ _ => True,fun _ _ _ => False,fun _ _ => True,fun _ _ _ _ => False⟩

theorem no_forwarding : embedded.entity ∧ (∀ msg dest, ¬ client.forwarded () msg dest) ∧
    ¬ UnintendedProxyOrIntermediary client () := by
  refine ⟨entity_inputs.1,fun _ _ => id,?_⟩
  rintro ⟨_,_,_,_,forwarded,_⟩
  exact forwarded

end CWE.XmlReferences.Examples
