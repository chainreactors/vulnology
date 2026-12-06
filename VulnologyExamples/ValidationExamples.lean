import Vulnology.CWE.CWE1284QuantityValidation
import Vulnology.CWE.CWE1285IndexValidation
import Vulnology.CWE.CWE1286SyntaxValidation
import Vulnology.CWE.CWE1287TypeValidation
import Vulnology.CWE.CWE1288ConsistencyValidation
import Vulnology.CWE.CWE1289EquivalenceValidation

/-! Executable examples of required input properties. The toy parser, numeric
aliases and type tags exercise obligations; they do not implement real protocol
grammars, path resolution or an external language's runtime. -/
namespace CWE.ValidationExamples

abbrev site (check : Input → Option Bool) : ValidationSite Input where
  inScope := fun _ => True
  received := fun _ => True
  mustValidate := fun _ => True
  check := check

abbrev quantity (check : Nat → Option Bool) : ProjectedValidation Nat Nat where
  site := site check
  extract := id
  valid := fun quantity => quantity ≤ 10

def quantityCheck (input : Nat) : Option Bool := some (decide (input ≤ 10))
def oversizedCheck (input : Nat) : Option Bool := some (decide (input ≤ 11))

theorem quantity_accepts_oversized : ImproperQuantityValidation (quantity oversizedCheck) 11 :=
  ⟨⟨trivial, trivial, trivial⟩, fun correct =>
    (by decide : ¬ (11 : Nat) ≤ 10) (Decision.accepted_implies_property correct rfl)⟩

theorem quantity_fixed (input : Nat) :
    ¬ ImproperQuantityValidation (quantity quantityCheck) input :=
  correctValidation_excludes_improperInputValidation (Decision.correct_decide _)

theorem missing_even_when_not_processed :
    ImproperQuantityValidation (quantity (fun _ => none)) 5 :=
  ⟨⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩

theorem performed_rejection_is_not_missing :
    (quantity quantityCheck).site.check 11 ≠ none ∧
      ¬ ImproperQuantityValidation (quantity quantityCheck) 11 :=
  ⟨Option.noConfusion, quantity_fixed 11⟩

theorem unnecessary_check_is_not_missing :
    ¬ ImproperInputValidation
      { site := { site (fun _ : Nat => none) with mustValidate := fun _ => False },
        property := fun n => n ≤ 10 } 5 := fun h => h.1.2.2

theorem unreceived_input_is_not_a_validation_occurrence :
    ¬ ImproperInputValidation
      { site := { site (fun _ : Nat => none) with received := fun _ => False },
        property := fun n => n ≤ 10 } 5 := fun h => h.1.2.1

theorem rejecting_valid_quantity_is_wrong :
    ImproperQuantityValidation (quantity (fun _ => some false)) 5 := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  rintro ⟨decision, present, agrees⟩
  have equal : false = decision := Option.some.inj present
  have allows := agrees.mpr (by decide)
  rw [← equal] at allows
  cases allows

structure IndexInput where
  targetLength : Nat
  position : Int
  checkedLength : Nat

abbrev indices (check : IndexInput → Option Bool) : IndexValidation IndexInput Nat where
  site := site check
  target := IndexInput.targetLength
  position := IndexInput.position
  admissible := fun length position => 0 ≤ position ∧ position < (length : Int)

def indexCheck (input : IndexInput) : Option Bool :=
  some (decide (0 ≤ input.position ∧ input.position < (input.targetLength : Int)))

def otherTargetCheck (input : IndexInput) : Option Bool :=
  some (decide (0 ≤ input.position ∧ input.position < (input.checkedLength : Int)))

def missingLowerBound (input : IndexInput) : Option Bool :=
  some (decide (input.position < (input.targetLength : Int)))

theorem index_checks_actual_target :
    ImproperIndexValidation (indices otherTargetCheck) ⟨1, 1, 2⟩ :=
  ⟨⟨trivial, trivial, trivial⟩, fun correct =>
    (by decide : ¬ (0 ≤ (1 : Int) ∧ 1 < (1 : Int)))
      (Decision.accepted_implies_property correct rfl)⟩

theorem negative_index_is_not_in_bounds :
    ImproperIndexValidation (indices missingLowerBound) ⟨2, -1, 2⟩ :=
  ⟨⟨trivial, trivial, trivial⟩, fun correct =>
    (by decide : ¬ (0 ≤ (-1 : Int) ∧ -1 < (2 : Int)))
      (Decision.accepted_implies_property correct rfl)⟩

theorem indices_fixed (input : IndexInput) :
    ¬ ImproperIndexValidation (indices indexCheck) input :=
  correctValidation_excludes_improperInputValidation (Decision.correct_decide _)

def parseSingle : List Nat → Option Nat
  | [value] => some value
  | _ => none

abbrev grammar (check : List Nat → Option Bool) : SyntaxValidation (List Nat) Nat where
  site := site check
  parse := parseSingle

def syntaxCheck (input : List Nat) : Option Bool := some (parseSingle input).isSome

theorem malformed_is_not_valid_syntax :
    ImproperSyntaxValidation (grammar (fun _ => some true)) [1, 2] := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  intro correct
  rcases Decision.accepted_implies_property correct rfl with ⟨value, parsed⟩
  cases parsed

theorem syntax_fixed (input : List Nat) :
    ¬ ImproperSyntaxValidation (grammar syntaxCheck) input := by
  apply correctValidation_excludes_improperInputValidation
  refine ⟨(parseSingle input).isSome, rfl, ?_⟩
  change (parseSingle input).isSome = true ↔ ∃ value, parseSingle input = some value
  cases parseSingle input <;> simp

inductive Tag where
  | number | text
  deriving DecidableEq

inductive Value where
  | number (value : Nat)
  | text (value : String)

def Value.tag : Value → Tag
  | .number _ => .number
  | .text _ => .text

structure TypedInput where
  claimed : Tag
  value : Value

abbrev types (check : TypedInput → Option Bool) : TypeValidation TypedInput Tag where
  site := site check
  infer := fun input => some input.value.tag
  expected := fun _ tag => tag = .number

def claimedTypeCheck (input : TypedInput) : Option Bool :=
  some (decide (input.claimed = .number))

def actualTypeCheck (input : TypedInput) : Option Bool :=
  some (decide (input.value.tag = .number))

theorem claimed_type_is_not_actual_type :
    ImproperTypeValidation (types claimedTypeCheck) ⟨.number, .text "7"⟩ := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  intro correct
  rcases Decision.accepted_implies_property correct rfl with ⟨tag, inferred, expected⟩
  have actual : Tag.text = tag := Option.some.inj inferred
  have expectedNumber : tag = Tag.number := expected
  exact Tag.noConfusion (actual.trans expectedNumber)

theorem types_fixed (input : TypedInput) :
    ¬ ImproperTypeValidation (types actualTypeCheck) input := by
  apply correctValidation_excludes_improperInputValidation
  refine ⟨decide (input.value.tag = .number), rfl, ?_⟩
  change decide (input.value.tag = .number) = true ↔
    ∃ tag, some input.value.tag = some tag ∧ tag = Tag.number
  simp

inductive Field where
  | length (count : Nat)
  | data (values : List Nat)

abbrev Record := Nat × List Nat

def fields (record : Record) : List Field := [.length record.1, .data record.2]

def consistent : List Field → Prop
  | [.length count, .data values] => count = values.length
  | _ => False

abbrev consistency (check : Record → Option Bool) : ProjectedValidation Record (List Field) where
  site := site check
  extract := fields
  valid := consistent

def consistencyCheck (record : Record) : Option Bool := some (decide (record.1 = record.2.length))
def quantityOnlyCheck (record : Record) : Option Bool := some (decide (record.1 ≤ 10))

theorem valid_quantity_does_not_establish_consistency :
    ¬ ImproperQuantityValidation (quantity quantityCheck) 1 ∧
      ImproperConsistencyValidation (consistency quantityOnlyCheck) (1, []) :=
  ⟨quantity_fixed 1, ⟨⟨trivial, trivial, trivial⟩, fun correct =>
    (by decide : ¬ (1 : Nat) = 0) (Decision.accepted_implies_property correct rfl)⟩⟩

theorem consistency_fixed (record : Record) :
    ¬ ImproperConsistencyValidation (consistency consistencyCheck) record :=
  correctValidation_excludes_improperInputValidation (Decision.correct_decide (record.1 = record.2.length))

abbrev aliases (check : Nat → Option Bool) : EquivalenceValidation Nat Nat where
  site := site check
  resolves := fun reference resource => resource = reference % 10
  forbidden := fun resource => resource = 0

def spellingCheck (reference : Nat) : Option Bool := some (decide (reference ≠ 0))
def resolvedCheck (reference : Nat) : Option Bool := some (decide (reference % 10 ≠ 0))

theorem spelling_misses_unsafe_equivalence :
    ImproperEquivalenceValidation (aliases spellingCheck) 10 := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  intro correct
  exact equivalence_check_accepts_no_unsafe_alias correct rfl (resource := 0) rfl rfl

theorem aliases_fixed (reference : Nat) :
    ¬ ImproperEquivalenceValidation (aliases resolvedCheck) reference := by
  apply correctValidation_excludes_improperInputValidation
  refine ⟨decide (reference % 10 ≠ 0), rfl, ?_⟩
  change decide (reference % 10 ≠ 0) = true ↔
    ∀ resource, resource = reference % 10 → resource ≠ 0
  simp

end CWE.ValidationExamples
