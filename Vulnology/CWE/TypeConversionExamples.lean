import Vulnology.CWE.TypeConversionModel

namespace CWE.TypeConversionExamples

inductive Representation where
  | external | internal
  deriving DecidableEq

/-- An independent non-numeric leaf-free Class example: a real conversion
operation increments an object id; the complete approved representation
conversion must preserve that id. No later sensitive use is supplied. -/
def convertObject (source : Nat) : Nat := source + 1

abbrev objectConversion : TypeConversion Nat Nat Nat Representation where
  inScope := fun _ => True
  source := id
  sourceType := fun _ => .external
  targetType := fun _ => .internal
  executes := fun request source sourceType targetType result =>
    source = request ∧ sourceType = .external ∧ targetType = .internal ∧ result = convertObject source
  contract := fun request source sourceType targetType result =>
    source = request ∧ sourceType = .external ∧ targetType = .internal ∧ result = source
  consumed := fun _ _ _ => False

theorem independent_complete_object_conversion_is_incorrect :
    IncorrectTypeConversion objectConversion 7 :=
  ⟨trivial, by decide, 8, ⟨rfl, rfl, rfl, rfl⟩, by rintro ⟨_, _, _, impossible⟩; cases impossible⟩

theorem unused_bad_conversion_does_not_supply_sensitive_calculation :
    ¬ IncorrectCalculation objectConversion.calculation 7 := by
  rintro ⟨_, _, _, _, _, impossible⟩
  exact impossible

abbrev correctObjectConversion : TypeConversion Nat Nat Nat Representation :=
  { objectConversion with executes := fun request source sourceType targetType result =>
      source = request ∧ sourceType = .external ∧ targetType = .internal ∧ result = source }

theorem independently_correct_object_conversion_is_safe (request : Nat) :
    ¬ IncorrectTypeConversion correctObjectConversion request :=
  correctConversions_exclude_incorrectTypeConversion (fun _ actual => actual)

abbrev sameTypeOperation : TypeConversion Nat Nat Nat Representation :=
  { objectConversion with targetType := fun _ => .external }

theorem same_type_bad_operation_is_not_cross_type_conversion :
    ¬ IncorrectTypeConversion sameTypeOperation 7 := by
  rintro ⟨_, different, _⟩
  exact different rfl

end CWE.TypeConversionExamples
