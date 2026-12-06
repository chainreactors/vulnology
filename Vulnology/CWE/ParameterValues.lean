import Vulnology.CWE.OccurrenceRule

/-! A named field/parameter/argument can have zero or several value positions.
Names and value roles use approved grammar slots; physical positions use the
shared deduplicated occurrence rules. Missing data retains its actual form, and
an absent value requires no fabricated occurrence. Unknown names belong to the
parameter model, rather than silently making every value unsupported. -/
namespace CWE

inductive ValuePresence (Value : Type u) where
  | data (value : Value)
  | empty
  | blank
  | null
  deriving DecidableEq

structure ObservedValue (Value : Type u) where
  occurrence : SyntaxOccurrence
  presence : ValuePresence Value
  deriving DecidableEq

structure ParameterValues (Value : Type u) where
  parameter : SyntaxOccurrence
  values : List (ObservedValue Value)
  deriving DecidableEq

def ParameterValues.supplied (p : ParameterValues Value) : List SyntaxOccurrence :=
  p.values.filterMap fun value => match value.presence with
    | .data _ => some value.occurrence
    | _ => none

def ParameterValues.occurrences (p : ParameterValues Value) : List SyntaxOccurrence :=
  p.values.map ObservedValue.occurrence

end CWE
