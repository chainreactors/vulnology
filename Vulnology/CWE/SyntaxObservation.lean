import Vulnology.CWE.CWE1286SyntaxValidation

namespace CWE.SyntaxValidation

/-- A single received input, with its independently parsed syntax tree and
the actual result returned by the designated checker for this input. -/
def observed (parsed : Option Tree) (required : Bool) (actual : Option Bool) : SyntaxValidation Unit Tree where
  site := { inScope := fun _ => True, received := fun _ => True,
            mustValidate := fun _ => required = true, check := fun _ => actual }
  parse _ := parsed

theorem observation_iff (parsed : Option Tree) (required : Bool) (actual : Option Bool) :
    ImproperSyntaxValidation (observed parsed required actual) () ↔
      required = true ∧ actual ≠ some parsed.isSome := by
  change ((True ∧ True ∧ required = true) ∧ ¬ Decision.Correct (∃ tree, parsed = some tree) actual) ↔ _
  cases parsed <;> cases required <;> cases actual with
  | none => simp [Decision.Correct]
  | some value => cases value <;> simp [Decision.Correct, Decision.Agrees]

end CWE.SyntaxValidation
