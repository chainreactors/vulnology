import Vulnology.Mod.TypeHandling

/-! Executable character-field protocol. Actual ASCII code units determine
lexical type, independently of untrusted claimed tags. The digit consumer checks
each actual code unit before decoding. This is not an external language typer. -/
namespace CWE.ElementTypeExamples

inductive Tag where
  | digit
  | letter
  | other
  deriving DecidableEq

structure Field where
  position : Nat
  code : Nat
  claimed : Tag
  deriving DecidableEq

abbrev Input := List Field

abbrev Digit (field : Field) : Prop := 48 ≤ field.code ∧ field.code ≤ 57

def typeOf (field : Field) : Tag :=
  if Digit field then .digit
  else if (65 ≤ field.code ∧ field.code ≤ 90) ∨ (97 ≤ field.code ∧ field.code ≤ 122) then .letter
  else .other

theorem typeOf_digit_iff (field : Field) : typeOf field = .digit ↔ Digit field := by
  unfold typeOf
  split
  next digit => exact ⟨fun _ => digit, fun _ => rfl⟩
  next notDigit =>
    constructor
    · intro impossible
      split at impossible <;> cases impossible
    · intro digit
      exact False.elim (notDigit digit)

theorem claimed_type_ignored (field : Field) (claimed : Tag) :
    typeOf { field with claimed := claimed } = typeOf field := rfl

def values (input : Input) : List Nat := input.map fun field => field.code - 48

def repaired (input : Input) : Option (List Nat) :=
  if input.all (fun field => decide (Digit field)) then some (values input) else none

def model (handle : Input → Option (List Nat)) : ElementTypeHandling Input Input (List Nat) Field Tag where
  observed := {
    flow := {
      inScope := fun _ => True
      produced := fun input wire => wire = input
      interpret := fun wire outcome => outcome = handle wire
      acceptable := fun input meaning => meaning = values input ∧ ∀ field ∈ input, typeOf field = .digit }
    received := fun _ => True
    intended := fun input outcome => outcome = none ∨
      (outcome = some (values input) ∧ ∀ field ∈ input, typeOf field = .digit)
    observes := fun _ wire _ fields => fields = wire }
  typeOf := fun _ => typeOf
  expected := fun _ _ tag => tag = .digit

def raw (input : Input) : Option (List Nat) := some (values input)

def letterClaimingDigit : Input := [⟨0, 65, .digit⟩]
def digitClaimingLetter : Input := [⟨0, 55, .letter⟩]
def punctuation : Input := [⟨0, 33, .digit⟩]
def mixed : Input := [⟨0, 55, .digit⟩, ⟨1, 65, .digit⟩]

theorem exposes {input : Input} {field : Field} (member : field ∈ input) (wrong : typeOf field ≠ .digit) :
    ImproperUnexpectedDataTypeHandling (model raw) input := by
  refine ⟨trivial, trivial, input, raw input, input, rfl, rfl, rfl, ⟨field, member, wrong⟩, ?_⟩
  rintro (impossible | ⟨_, all⟩)
  · cases impossible
  · exact wrong (all field member)

theorem actual_letter : ImproperUnexpectedDataTypeHandling (model raw) letterClaimingDigit :=
  exposes (field := ⟨0, 65, .digit⟩) (by simp [letterClaimingDigit]) (by decide)

theorem other_actual_type : ImproperUnexpectedDataTypeHandling (model raw) punctuation :=
  exposes (field := ⟨0, 33, .digit⟩) (by simp [punctuation]) (by decide)

theorem one_bad_field : ImproperUnexpectedDataTypeHandling (model raw) mixed :=
  exposes (field := ⟨1, 65, .digit⟩) (by simp [mixed]) (by decide)

theorem actual_digit_safe : ¬ ImproperUnexpectedDataTypeHandling (model raw) digitClaimingLetter := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  refine Or.inr ⟨rfl, ?_⟩
  intro field member
  simp [digitClaimingLetter] at member
  subst field
  rfl

def wrongValue (_ : Input) : Option (List Nat) := some []

theorem value_error_not_type_error :
    ¬ ImproperUnexpectedDataTypeHandling (model wrongValue) digitClaimingLetter := by
  rintro ⟨_, _, wire, _, fields, produced, _, observed, ⟨field, member, unexpected⟩, _⟩
  subst fields
  subst wire
  simp [digitClaimingLetter] at member
  subst field
  exact unexpected rfl

def flexible : ElementTypeHandling Input Input (List Nat) Field Tag :=
  { model raw with expected := fun _ _ _ => True }

theorem allowed_type_not_error (input : Input) : ¬ ImproperUnexpectedDataTypeHandling flexible input := by
  rintro ⟨_, _, _, _, _, _, _, _, ⟨_, _, unexpected⟩, _⟩
  exact unexpected trivial

def unobserved : ElementTypeHandling Input Input (List Nat) Field Tag :=
  { model raw with observed := { (model raw).observed with observes := fun _ _ _ _ => False } }

theorem no_observation : ¬ ImproperUnexpectedDataTypeHandling unobserved letterClaimingDigit := by
  rintro ⟨_, _, _, _, _, _, _, impossible, _⟩
  cases impossible

def notReceived : ElementTypeHandling Input Input (List Nat) Field Tag :=
  { model raw with observed := { (model raw).observed with received := fun _ => False } }

theorem not_received : ¬ ImproperUnexpectedDataTypeHandling notReceived letterClaimingDigit := by
  rintro ⟨_, impossible, _⟩
  cases impossible

def outside : ElementTypeHandling Input Input (List Nat) Field Tag :=
  { model raw with observed := { (model raw).observed with flow := {
    (model raw).observed.flow with inScope := fun _ => False } } }

theorem outside_scope : ¬ ImproperUnexpectedDataTypeHandling outside letterClaimingDigit := by
  rintro ⟨impossible, _⟩
  cases impossible

theorem correct_rejection (input : Input) : ¬ ImproperUnexpectedDataTypeHandling (model (fun _ => none)) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome _ interpreted
  exact Or.inl interpreted

theorem repaired_correct (input : Input) : (model repaired).observed.intended input (repaired input) := by
  unfold repaired
  split
  next all =>
    refine Or.inr ⟨rfl, ?_⟩
    have digits : ∀ field ∈ input, Digit field := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using all
    intro field member
    exact (typeOf_digit_iff field).mpr (digits field member)
  next => exact Or.inl rfl

theorem repaired_all_safe (input : Input) : ¬ ImproperUnexpectedDataTypeHandling (model repaired) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact repaired_correct input

theorem actual_letter_classification : typeOf ⟨0, 65, .digit⟩ = .letter := rfl

theorem actual_digit_classification : typeOf ⟨0, 55, .letter⟩ = .digit := rfl

theorem absence_of_elements : ¬ ImproperUnexpectedDataTypeHandling (model wrongValue) [] := by
  rintro ⟨_, _, wire, _, fields, produced, _, observed, ⟨_, member, _⟩, _⟩
  subst fields
  subst wire
  cases member

end CWE.ElementTypeExamples
