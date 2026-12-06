import Vulnology.CWE.ValidationSite
import Vulnology.CWE.MessageFlowModel

namespace CWE

/-- One call, producer, returned value and applicable output policy. A complete
observation can record an omitted check. A missing observation supplies no decision. -/
structure GenerativeOutputBoundary (Call Producer Output Policy : Type) where
  invokes : Call → Producer → Prop
  notDirectlyControlled : Call → Producer → Prop
  returned : Call → Producer → Output → Prop
  validation : InputValidation (Call × Output × Policy)
  observed : Call → Output → Policy → Prop
  used : Call → Output → Policy → Prop

namespace GenerativeOutputBoundary

variable {C G V P T : Type}

def Defect (m : GenerativeOutputBoundary C G V P) (c : C) (value : V) (policy : P) : Prop :=
  let input := (c, value, policy)
  m.validation.site.check input = none ∨
    ¬ m.validation.property input ∧ (m.validation.site.check input = some true ∨ m.used c value policy)

def Occurrence (m : GenerativeOutputBoundary C G V P) (c : C) (g : G) (v : V) (p : P) : Prop :=
  m.invokes c g ∧ m.notDirectlyControlled c g ∧ m.returned c g v ∧
    m.validation.Applies (c,v,p) ∧ m.observed c v p ∧ m.Defect c v p

def _root_.CWE.ImproperValidationOfGenerativeOutput (m : GenerativeOutputBoundary C G V P) (c : C) : Prop :=
  ∃ g v p, m.Occurrence c g v p

theorem excludes {m : GenerativeOutputBoundary C G V P} {c : C}
    (guard : ∀ g v p, m.invokes c g → m.notDirectlyControlled c g → m.returned c g v →
      m.validation.Applies (c,v,p) → m.observed c v p →
      (m.validation.site.check (c,v,p)).isSome = true ∧
      ((m.validation.site.check (c,v,p) = some true ∨ m.used c v p) → m.validation.property (c,v,p))) :
    ¬ ImproperValidationOfGenerativeOutput m c := by
  rintro ⟨g, v, p, call, indirect, output, applies, observed, defect⟩
  obtain ⟨present, sound⟩ := guard g v p call indirect output applies observed
  rcases defect with missing | ⟨outside, admitted⟩
  · simp [missing] at present
  · exact outside (sound admitted)

/-- Transfer needs this output to have crossed the specified consuming boundary
and an actual nonconforming interpretation there, including failed parsing. -/
theorem to_707 {m : GenerativeOutputBoundary C G V P} {c : C} (flow : MessageFlow C V T)
    (bad : ImproperValidationOfGenerativeOutput m c) (scope : flow.inScope c)
    (crossed : ∀ g v p, m.Occurrence c g v p → flow.produced c v)
    (unsafeResult : ∀ g v p, m.Occurrence c g v p → ∃ result, flow.interpret v result ∧ ¬ flow.SafeResult c result) :
    ImproperNeutralization flow c := by
  obtain ⟨g, v, p, occurrence⟩ := bad
  obtain ⟨result, observed, outOfPolicy⟩ := unsafeResult g v p occurrence
  exact ⟨scope, v, result, crossed g v p occurrence, observed, outOfPolicy⟩

/-- A finite observation of a single applicable policy on the actual return. -/
structure Assessment where
  uncontrolled : Bool
  complete : Bool
  decision : Option Bool
  permitted : Bool
  used : Bool

def Assessment.model (a : Assessment) : GenerativeOutputBoundary Unit Unit Unit Unit where
  invokes _ _ := True
  notDirectlyControlled _ _ := a.uncontrolled = true
  returned _ _ _ := True
  validation := ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => a.decision⟩, fun _ => a.permitted = true⟩
  observed _ _ _ := a.complete = true
  used _ _ _ := a.used = true

theorem Assessment.finding_iff (a : Assessment) : ImproperValidationOfGenerativeOutput a.model () ↔
    a.uncontrolled = true ∧ a.complete = true ∧
    (a.decision = none ∨ a.permitted ≠ true ∧ (a.decision = some true ∨ a.used = true)) := by
  simp [ImproperValidationOfGenerativeOutput, Occurrence, Defect, Assessment.model, InputValidation.Applies]

def benignConsumer : MessageFlow Unit Unit Unit :=
  ⟨fun _ => True, fun _ _ => True, fun _ result => result = some (), fun _ _ => True⟩

theorem missing_without_707 :
    ImproperValidationOfGenerativeOutput (Assessment.mk true true none true true).model () ∧
    ¬ ImproperNeutralization benignConsumer () := by
  refine ⟨(Assessment.finding_iff _).mpr ⟨rfl, rfl, Or.inl rfl⟩, ?_⟩
  rintro ⟨_, _, result, _, interpreted, outOfPolicy⟩
  change result = some () at interpreted
  subst result
  exact outOfPolicy trivial

end GenerativeOutputBoundary
end CWE
