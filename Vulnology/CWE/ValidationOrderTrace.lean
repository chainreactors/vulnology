import Vulnology.CWE.ValidationOrderCore

namespace CWE.ValidationTrace

inductive Event (Value : Type) where
  | checked (value : Value) (decision : Bool)
  | transformed (input output : Value)
  deriving DecidableEq

abbrev Trace (Value : Type) := List (Event Value)
abbrev Call (Value : Type) := (Value → StateM (Trace Value) Value) →
  (Value → StateM (Trace Value) Bool) → Value → StateM (Trace Value) (Option Value)

/-- Observe the calls made by the supplied implementation, including their order and operands. -/
def run (call : Call V) (protect : V → V) (valid : V → Bool) (input : V) : Option V × Trace V :=
  let transform := fun x events => (protect x, events ++ [.transformed x (protect x)])
  let check := fun x events => (valid x, events ++ [.checked x (valid x)])
  (call transform check input).run []

/-- The positions and values of both calls come from the same trace. -/
structure Sites (events : Trace V) (input output : V) where
  check : Nat
  transform : Nat
  decision : Bool
  checked : events[check]? = some (.checked input decision)
  applied : events[transform]? = some (.transformed input output)

def transformation (events : Trace V) (input output : V) (position : Nat) (valid : V → Bool) :
    DataTransformation Unit V where
  inScope _ := True
  input _ := input
  output _ := output
  performed _ x y := events[position]? = some (.transformed x y)
  required _ x := valid x = true

def Sites.sequence {events : Trace V} {input output} (s : Sites events input output)
    (valid : V → Bool) (requiresFirst relies : Prop) :
    ValidationOrder (transformation events input output s.transform valid) Nat where
  validation := {
    site := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => some s.decision⟩
    extract := fun _ => input
    valid := fun x => valid x = true }
  inputBinding _ := rfl
  scopeBinding _ := Iff.rfl
  propertyBinding _ _ := Iff.rfl
  order := ⟨Nat.lt, Nat.lt_irrefl, Nat.lt_trans⟩
  checkedAt _ := s.check
  transformedAt _ := s.transform
  requiresTransformFirst _ := requiresFirst
  reliesOnPrecheck _ := relies

/-- For these single-gate programs the approved boundary is the returned value.
The traces for each implementation establish which decision gated that return. -/
def Witness (result : Option V × Trace V) (input : V) (protect : V → V) (valid : V → Bool)
    (requiresFirst : Prop) := ∃ output, result.1 = some output ∧ ∃ s : Sites result.2 input output,
  EarlyValidation (s.sequence valid requiresFirst
    (result.2 = [.checked input true, .transformed input output])) (fun _ x y => y = protect x) ()

theorem checked_then_protected (protect : V → V) (valid : V → Bool) (input : V)
    (modifies : ∃ x, x ≠ protect x) :
    Witness (some (protect input), [.checked input true, .transformed input (protect input)])
      input protect valid True := by
  let sites : Sites [.checked input true, .transformed input (protect input)] input (protect input) :=
    ⟨0, 1, true, rfl, rfl⟩
  obtain ⟨x, changed⟩ := modifies
  exact ⟨_, rfl, sites, ⟨⟨trivial, trivial, trivial⟩, sites.applied, trivial, rfl,
    ⟨true, rfl⟩, (by decide : (0 : Nat) < 1)⟩, rfl, x, protect x, rfl, changed⟩

theorem protected_then_checked (protect : V → V) (valid : V → Bool) (input : V) (returned : Option V)
    (decision : Bool) (requiresFirst : Prop) :
    ¬ Witness (returned, [.transformed input (protect input), .checked (protect input) decision])
      input protect valid requiresFirst := by
  rintro ⟨output, _, s, early, _⟩
  have applied := s.applied
  have first : s.transform = 0 := by
    cases h : s.transform with
    | zero => rfl
    | succ n => cases n <;> simp [h] at applied
  have before : s.check < s.transform := early.2.2.2.2.2
  omega

end CWE.ValidationTrace
