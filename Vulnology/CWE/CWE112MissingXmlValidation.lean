import Vulnology.CWE.CWE1286SyntaxValidation

/-! CWE-112, Base. The occurrence fixes one received XML document and its
decision boundary. The schema includes its reviewed version and context.
A decision is present only for a completed check of that document under
that schema by this boundary. Both schema outcomes are performed checks. -/
namespace CWE

structure XMLIntake (Occurrence Origin Schema : Type) where
  origin : Occurrence → Origin
  untrusted : Origin → Prop
  accepted : Occurrence → Prop
  properSchema : Occurrence → Schema
  decision : Occurrence → Schema → Option Bool

abbrev MissingXMLValidation (x : XMLIntake I O S) (i : I) : Prop :=
  x.untrusted (x.origin i) ∧ x.accepted i ∧ x.decision i (x.properSchema i) = none

/-- For syntax governed by the proper schema, this projection selects its
own validation decision even if another check happened to agree. -/
def XMLIntake.schemaSyntax (x : XMLIntake I O S) (parse : I → Option Tree) : SyntaxValidation I Tree where
  site := { inScope := fun i => x.untrusted (x.origin i), received := x.accepted,
            mustValidate := fun _ => True, check := fun i => x.decision i (x.properSchema i) }
  parse := parse

theorem missingXMLValidation_implies_syntax {x : XMLIntake I O S} {i : I}
    (missing : MissingXMLValidation x i) (parse : I → Option Tree) :
    ImproperSyntaxValidation (x.schemaSyntax parse) i := by
  refine ⟨⟨missing.1, missing.2.1, trivial⟩, ?_⟩
  change ¬ Decision.Correct _ (x.decision i (x.properSchema i))
  simp [missing.2.2, Decision.Correct]

theorem missingXMLValidation_implies_input {x : XMLIntake I O S} {i : I}
    (missing : MissingXMLValidation x i) (parse : I → Option Tree) :
    ImproperInputValidation (x.schemaSyntax parse).validation i :=
  missingXMLValidation_implies_syntax missing parse

/-- A different syntax checker correctly accepts this well-formed record.
The designated schema check is absent at the same intake. -/
theorem missingXMLValidation_with_correct_other_check :
    ∃ (x : XMLIntake Unit Unit Unit) (other : SyntaxValidation Unit Unit),
      MissingXMLValidation x () ∧
      ¬ ImproperSyntaxValidation other () ∧ ¬ ImproperInputValidation other.validation () := by
  let x : XMLIntake Unit Unit Unit := ⟨id, fun _ => True, fun _ => True, id, fun _ _ => none⟩
  let other : SyntaxValidation Unit Unit :=
    ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => some true⟩, fun _ => some ()⟩
  have correct : other.validation.Correct () := by
    change Decision.Correct (∃ t : Unit, some () = some t) (some true)
    simp [Decision.Correct, Decision.Agrees]
  have excludes := correctValidation_excludes_improperInputValidation correct
  exact ⟨x, other, ⟨trivial, trivial, rfl⟩, excludes, excludes⟩

end CWE
