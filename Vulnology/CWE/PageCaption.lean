import Vulnology.CWE.WebPageGeneration

namespace CWE.WebPageGeneration

inductive Role where | text | formatting | activeContent
  deriving DecidableEq

/-- Assessment of one contribution. The identity of the generation and the
identity of the page delivered to the reader are independently bound. -/
structure Caption where
  generated : String
  delivered : String
  author : String
  reader : String
  role : Role

def Caption.model (c : Caption) : WebPageGeneration Unit String Role String where
  elements := {
    flow := ⟨fun _ => True, fun _ w => w = c.generated,
      fun w o => w = c.generated ∧ o = some c.role, fun _ r => r = .text⟩
    received := fun _ => True
    externallyInfluenced := fun _ => True
    constructed := fun _ => True
    special := fun _ w => w = c.generated ∧ c.role ≠ .text
    intended := fun _ o => o = some .text }
  contributes a _ w := a = c.author ∧ w = c.generated
  servedTo w r := w = c.delivered ∧ r = c.reader
  browserControl _ w r m := w = c.generated ∧ r = c.reader ∧ m = .activeContent

abbrev Caption.violation (c : Caption) := ImproperNeutralizationDuringWebPageGeneration c.model ()

theorem Caption.violation_iff (c : Caption) :
    c.violation ↔ c.author ≠ c.reader ∧ c.generated = c.delivered ∧ c.role = .activeContent := by
  constructor
  · rintro ⟨_, _, _, _, w, o, ⟨hw, _, ⟨_, ho⟩, _⟩, a, r, m, diff,
      ⟨ha, _⟩, ⟨hd, hr⟩, hm, _, _, active⟩
    exact ⟨ha ▸ hr ▸ diff, hw.symm.trans hd, (Option.some.inj (ho.symm.trans hm)).trans active⟩
  · rintro ⟨diff, delivered, active⟩
    refine ⟨trivial, trivial, trivial, trivial, c.generated, some c.role,
      ⟨rfl, ⟨rfl, ?_⟩, ⟨rfl, rfl⟩, ?_⟩, c.author, c.reader, c.role,
      diff, ⟨rfl, rfl⟩, ⟨delivered, rfl⟩, rfl, rfl, rfl, active⟩
    · simp [Caption.model, active]
    · simp [Caption.model, active]

instance (c : Caption) : Decidable c.violation := decidable_of_iff _ c.violation_iff.symm

theorem Caption.only_author (c : Caption) (self : c.author = c.reader) : ¬ c.violation :=
  fun h => (c.violation_iff.mp h).1 self

theorem Caption.other_page (c : Caption) (different : c.generated ≠ c.delivered) : ¬ c.violation :=
  fun h => different (c.violation_iff.mp h).2.1

theorem Caption.formatting_only (c : Caption) (style : c.role = .formatting) :
    DownstreamInjection c.model.elements () ∧ ¬ c.violation := by
  refine ⟨⟨⟨trivial, trivial, c.generated, some c.role, rfl, ⟨rfl, ?_⟩, ⟨rfl, rfl⟩, ?_⟩,
    trivial, trivial⟩, fun h => ?_⟩
  · simp [Caption.model, style]
  · simp [Caption.model, style]
  · have := (c.violation_iff.mp h).2.2
    simp [style] at this

end CWE.WebPageGeneration
