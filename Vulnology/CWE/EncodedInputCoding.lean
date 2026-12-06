import Vulnology.CWE.EncodedInput
import Vulnology.Mod.RepresentationTransformation

namespace CWE.EncodedInput

/-- The original meaning label is recovered only from the independently
approved equivalence class. A rejected conversion has no completed output. -/
def Observation.coding (e : Observation) : CodingTransformation Unit String (Option String) String where
  direction := .decode
  representation := {
    transformation := ⟨fun _ => True,fun _ => e.original,fun _ => e.actual,
      fun _ source target => source = e.original ∧ target = e.actual ∧ target.isSome = true,
      fun _ => e.permits⟩
    sourceMeaning := fun _ source meaning => meaning = source
    targetMeaning := fun _ target meaning => ∃ text, target = some text ∧
      meaning = (if e.sameMeaning text then e.original else text) }

theorem to_172 {e : Observation} {kind : Aspect} {text : String} (child : e.meaning kind)
    (deliver : e.requirement = .deliver) (returned : e.actual = some text) : ImproperEncodingOrDecoding e.coding () := by
  have refused := ((e.meaning_iff kind).mp child).2
  rw [returned] at refused
  have changed : ¬ e.sameMeaning text := fun same => refused ⟨deliver,same⟩
  apply lostMeaning_implies_nonEquivalentTransformation (meaning := e.original) trivial
  · exact ⟨rfl,rfl,by change e.actual.isSome = true; simp [returned]⟩
  · rfl
  · rintro ⟨other,observed,original⟩
    change e.actual = some other at observed
    rw [returned] at observed
    obtain rfl := Option.some.inj observed
    simp [changed] at original
    exact changed (Or.inl original.symm)

theorem rejected_without_172 {e : Observation} (refused : e.actual = none) :
    ¬ ImproperEncodingOrDecoding e.coding () := by
  rintro ⟨_,⟨_,_,applied⟩,_⟩
  change e.actual.isSome = true at applied
  simp [refused] at applied

end CWE.EncodedInput
