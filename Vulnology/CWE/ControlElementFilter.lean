import Vulnology.CWE.SpecialElementModel

namespace CWE

/-- The element identifies the user contribution in its input context.
Its control role is assessed after filtering in the grammar of this output.
Implementations may preserve, quote, encode, or remove the representation. -/
structure ControlElementFilter (Input Wire Meaning Element : Type) where
  elements : SpecialElementFlow Input Wire Meaning
  contributes : Input → Element → Prop
  dataOnly : Input → Element → Prop
  canControl : Input → Element → Wire → Prop

variable {I W M E : Type} {m : ControlElementFilter I W M E} {i : I}

def FailureToSanitizeIntoDataPlane (m : ControlElementFilter I W M E) (i : I) : Prop :=
  m.elements.flow.inScope i ∧ m.elements.received i ∧ ∃ e w,
    m.contributes i e ∧ m.dataOnly i e ∧ m.elements.flow.produced i w ∧ m.canControl i e w

theorem ControlElementFilter.separated (separate : ∀ e w, m.contributes i e → m.dataOnly i e →
    m.elements.flow.produced i w → ¬ m.canControl i e w) : ¬ FailureToSanitizeIntoDataPlane m i := by
  rintro ⟨_, _, e, w, user, data, produced, control⟩
  exact separate e w user data produced control

theorem ControlElementFilter.to_downstream (bad : FailureToSanitizeIntoDataPlane m i)
    (external : ∀ e, m.contributes i e → m.elements.externallyInfluenced i)
    (built : m.elements.constructed i)
    (special : ∀ e w, m.canControl i e w → m.elements.special i w)
    (used : ∀ e w, m.dataOnly i e → m.elements.flow.produced i w → m.canControl i e w →
      ∃ outcome, m.elements.flow.interpret w outcome ∧ ¬ m.elements.intended i outcome) :
    DownstreamInjection m.elements i := by
  obtain ⟨scope, received, e, w, user, data, output, control⟩ := bad
  obtain ⟨outcome, interpreted, unintended⟩ := used e w data output control
  exact ⟨⟨scope, received, w, outcome, output, special e w control, interpreted, unintended⟩,
    external e user, built⟩

/-- A filter can return a value with control implications before any
downstream message is constructed. -/
theorem ControlElementFilter.before_construction :
    ∃ f : ControlElementFilter Unit Unit Unit Unit,
      FailureToSanitizeIntoDataPlane f () ∧ ¬ DownstreamInjection f.elements () := by
  let flow : SpecialElementFlow Unit Unit Unit := {
    flow := ⟨fun _ => True, fun _ _ => True, fun _ _ => False, fun _ _ => True⟩
    received := fun _ => True
    externallyInfluenced := fun _ => True
    constructed := fun _ => False
    special := fun _ _ => True
    intended := fun _ _ => True }
  exact ⟨⟨flow, fun _ _ => True, fun _ _ => True, fun _ _ _ => True⟩,
    ⟨trivial, trivial, (), (), trivial, trivial, trivial, trivial⟩, fun bad => bad.2.2⟩

end CWE
