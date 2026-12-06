import Vulnology.CWE.ExceptionTypeBreadth

namespace CWE.ExceptionType

def Permitted (sub : T → T → Prop) (bounds : List T) (t : T) : Prop :=
  ∃ bound ∈ bounds, sub t bound

/-- A site's nominal domain includes both a permitted type and a type outside
the contract. A wholly unrelated exception has a different typing error. -/
def CrossesBoundary (sub : T → T → Prop) (s : Site T) : Prop :=
  (∃ t, sub t s.nominal ∧ Permitted sub s.bounds t) ∧
  (∃ t, sub t s.nominal ∧ ¬ Permitted sub s.bounds t)

/-- In single inheritance, all ancestors of a given type are comparable.
This makes a finite upper-bound check complete over the nominal type domain,
including types outside the observed set of thrown instances. -/
theorem tooBroad_iff_crosses_boundary (sub : T → T → Prop) (s : Site T)
    (refl : ∀ t, sub t t)
    (trans : ∀ {x y z}, sub x y → sub y z → sub x z)
    (ancestors : ∀ {t x y}, sub t x → sub t y → sub x y ∨ sub y x) :
    TooBroad sub s ↔ CrossesBoundary sub s := by
  constructor
  · rintro ⟨⟨b, mem, below⟩, outside⟩
    exact ⟨⟨b, below, b, mem, refl b⟩, ⟨s.nominal, refl _, outside⟩⟩
  · rintro ⟨⟨i, inside, b, mem, permitted⟩, ⟨o, covered, excluded⟩⟩
    have noUpper : ¬ Permitted sub s.bounds s.nominal := by
      rintro ⟨upper, approved, includes⟩
      exact excluded ⟨upper, approved, trans covered includes⟩
    refine ⟨⟨b, mem, ?_⟩, noUpper⟩
    exact (ancestors permitted inside).resolve_right (fun within => noUpper ⟨b, mem, within⟩)

/-- With multiple incomparable parents, two categories can overlap without
one being an upper bound of the other. -/
private inductive Diamond where | left | right | both
  deriving DecidableEq

private def diamondSub (child parent : Diamond) := child = parent ∨ child = .both

theorem multiple_parents_boundary :
    ∃ (T : Type) (sub : T → T → Prop) (s : Site T),
      (∀ t, sub t t) ∧ (∀ {x y z}, sub x y → sub y z → sub x z) ∧
      CrossesBoundary sub s ∧ ¬ TooBroad sub s := by
  refine ⟨Diamond, diamondSub, ⟨.handler, .left, [.right]⟩, fun _ => Or.inl rfl, ?_, ?_, ?_⟩
  · rintro x y z (rfl | both) next
    · exact next
    · exact Or.inr both
  · refine ⟨⟨.both, Or.inr rfl, .right, by simp, Or.inr rfl⟩, ⟨.left, Or.inl rfl, ?_⟩⟩
    simp [Permitted, diamondSub]
  · simp [TooBroad, diamondSub]

end CWE.ExceptionType
