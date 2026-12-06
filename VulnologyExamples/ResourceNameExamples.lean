import Vulnology.Mod.ReferenceResolution
import Vulnology.CWE.InputValidationProperties
import Vulnology.CWE.ResourceNames

namespace CWE.ResourceNaming.Examples

def policy (decision : Option Bool) (allowed : Bool) : InputValidation (Unit × Unit) :=
  ⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => decision⟩,fun _ => allowed = true⟩

/-- Abstract resources have no executable interpretation. The observed
ordinary target is local; another feasible resolution can lie outside. -/
def names (openFile possibleOutside : Bool) (nameDecision inputDecision : Option Bool) :
    ResourceNaming Unit Unit Unit Bool where
  reference := ⟨fun _ => True, fun _ _ => True, fun _ _ r => r = false ∨ possibleOutside = true,
    fun _ r => r = false, fun _ _ r => openFile = true ∧ r = false⟩
  received _ _ := True
  constructs _ _ _ := True
  retained _ _ := openFile = true ∨ nameDecision = none
  identifier _ _ _ := True
  nameRestriction := policy nameDecision false
  inputRestriction := policy inputDecision false

theorem missing (b o : Bool) : (names b o none none).nameFailure () () () :=
  ⟨trivial,trivial,trivial,Or.inl ⟨⟨trivial,trivial,trivial⟩,Decision.absent_not_correct _⟩⟩

theorem built_only : ImproperRestrictionOfResourceNames (names false true none none) () ∧
    ¬ ImproperControlOfResourceIdentifiers (names false true none none) () :=
  ⟨⟨(),(),missing _ _⟩, unused (fun _ _ used => Bool.noConfusion used.1)⟩

theorem possible_outside : ImproperRestrictionOfResourceNames (names true true none none) () ∧
    ImproperControlOfResourceIdentifiers (names true true none none) () :=
  constructed_to_identifier (missing _ _) trivial (Or.inl ⟨⟨trivial,trivial,trivial⟩, Decision.absent_not_correct _⟩) trivial
    ⟨false,rfl,rfl⟩ ⟨true,Or.inr rfl,by change true ≠ false; decide⟩

theorem all_observed_targets_inside :
    ImproperControlOfResourceIdentifiers (names true true none none) () ∧
    ∀ n r, (names true true none none).reference.uses () n r → (names true true none none).reference.intended () r :=
  ⟨possible_outside.2,fun _ _ used => used.2⟩

theorem contained : ¬ ImproperControlOfResourceIdentifiers (names true false none none) () := by
  rintro ⟨_,_,_,_,_,_,_,_,r,resolved,outside⟩
  rcases resolved with h | h
  · exact outside h
  · cases h

theorem wrong_admission : ImproperRestrictionOfResourceNames (names false false (some true) none) () := by
  refine ⟨(),(),trivial,trivial,trivial,Or.inl ⟨⟨trivial,trivial,trivial⟩,?_⟩⟩
  intro right
  have allowed := Decision.accepted_implies_property right rfl
  exact Bool.noConfusion allowed

theorem correct_denial : ¬ ImproperRestrictionOfResourceNames (names false false (some false) none) () := by
  rintro ⟨_,_,_,_,_,wrong | ⟨_,_,retained,_⟩⟩
  · exact wrong.2 ⟨false,rfl,Iff.rfl⟩
  · rcases retained with h | h <;> cases h

theorem ignored_denial : ImproperRestrictionOfResourceNames (names true true (some false) (some false)) () ∧
    ImproperControlOfResourceIdentifiers (names true true (some false) (some false)) () := by
  apply constructed_to_identifier (i := ()) (n := ())
  · exact ⟨trivial,trivial,trivial,Or.inr ⟨⟨trivial,trivial,trivial⟩,rfl,Or.inl rfl,Bool.false_ne_true⟩⟩
  · trivial
  · exact Or.inr ⟨⟨trivial,trivial,trivial⟩,rfl,trivial,Bool.false_ne_true⟩
  · trivial
  · exact ⟨false,rfl,rfl⟩
  · exact ⟨true,Or.inr rfl,(Ne.symm Bool.false_ne_true)⟩

end CWE.ResourceNaming.Examples
