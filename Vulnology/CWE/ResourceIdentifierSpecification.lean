import Vulnology.CWE.ResourceIdentifiers
import Vulnology.Mod.CallerSpecification

namespace CWE.ResourceIdentifiers

/-- Apply the caller model to an actual assignment and the independently
applicable normative uniqueness requirement for this identifier. -/
abbrev caller (m : ResourceIdentifiers C W R I) (observed : C → W → I → Prop)
    (governs : C → I → CallerSpecification.Origin → S → Prop) :
    CallerSpecification.Model C I Unit W S where
  behavior _ := {
    inScope := fun _ => True
    specified := fun c key _ => m.requiresUnique c key
    performs := fun c key _ w => m.possible c w ∧ observed c w key
    conforms := fun c key _ w => ¬ m.Shares c w key }
  required := fun c key _ => governs c key

theorem duplicate_resources_at_caller {m : ResourceIdentifiers C W R I} {c : C}
    (observed : C → W → I → Prop) (governs : C → I → CallerSpecification.Origin → S → Prop)
    (collision : UseOfMultipleResourcesWithDuplicateIdentifier m c)
    (applicable : ∀ key w, m.requiresUnique c key → m.possible c w → m.Shares c w key →
      observed c w key ∧ ∃ origin spec, governs c key origin spec) :
    ImproperFollowingOfSpecificationByCaller (m.caller observed governs) c := by
  obtain ⟨key, w, unique, possible, shared⟩ := collision
  obtain ⟨used, origin, spec, bound⟩ := applicable key w unique possible shared
  exact ⟨origin, spec, trivial, key, (), w, ⟨unique, bound⟩, ⟨possible, used⟩, fun single => single shared⟩

theorem local_uniqueness_without_caller_requirement (m : ResourceIdentifiers C W R I)
    (observed : C → W → I → Prop) (c : C) :
    ¬ ImproperFollowingOfSpecificationByCaller (m.caller observed (S := Unit) (fun _ _ _ _ => False)) c := by
  rintro ⟨_, _, _, _, _, _, ⟨_, applicable⟩, _⟩
  exact applicable

end CWE.ResourceIdentifiers
