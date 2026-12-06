namespace CWE.Conventions

inductive ArtifactKind where
  | sourceCode
  | architecture
  | design
  | documentation
  | other
  deriving DecidableEq

inductive Facet where
  | indentation
  | whitespace
  | comments
  | prologue
  | naming
  | otherStyle
  | general
  deriving DecidableEq

def Facet.isStyle : Facet → Bool
  | .general => false
  | _ => true

def Facet.isWhitespace : Facet → Bool
  | .indentation | .whitespace => true
  | _ => false

inductive CheckError (Failure : Type) where
  | outsideScope
  | inspection (failure : Failure)
  deriving DecidableEq

/-- A rule is approved independently of its artifact. Sites identify observed
mismatches; an empty assessment is meaningful only after a successful check. -/
structure Rule (Artifact Site Failure : Type) where
  id : String
  facet : Facet
  applies : Artifact → Bool
  inspect : Artifact → Except Failure (List Site)

def Rule.check {Artifact Site Failure : Type} (rule : Rule Artifact Site Failure) (artifact : Artifact) :
    Except (CheckError Failure) (List Site) :=
  if rule.applies artifact then (rule.inspect artifact).mapError .inspection else .error .outsideScope

def Rule.violated {Artifact Site Failure : Type} (rule : Rule Artifact Site Failure) (artifact : Artifact) : Prop :=
  (rule.check artifact).toOption.map (fun sites => !sites.isEmpty) = some true

instance {Artifact Site Failure : Type} (rule : Rule Artifact Site Failure) (artifact : Artifact) :
    Decidable (rule.violated artifact) := by
  unfold Rule.violated
  infer_instance

def Rule.conforms {Artifact Site Failure : Type} (rule : Rule Artifact Site Failure) (artifact : Artifact) : Prop :=
  (rule.check artifact).toOption.map List.isEmpty = some true

instance {Artifact Site Failure : Type} (rule : Rule Artifact Site Failure) (artifact : Artifact) :
    Decidable (rule.conforms artifact) := by
  unfold Rule.conforms
  infer_instance

/-- A total inspection over its declared artifact type returns all offending sites. -/
def reportedRule (name : String) (facet : Facet) (sites : Artifact → List Site) :
    Rule Artifact Site Empty where
  id := name
  facet := facet
  applies _ := true
  inspect artifact := .ok (sites artifact)

theorem reportedRule_violated_iff (name : String) (facet : Facet) (sites : Artifact → List Site)
    (artifact : Artifact) : (reportedRule name facet sites).violated artifact ↔ sites artifact ≠ [] := by
  cases found : sites artifact <;>
    simp [Rule.violated, Rule.check, reportedRule, found, Except.mapError, Except.toOption]

structure Assessment (Artifact Site Failure : Type) where
  artifact : Artifact
  kind : ArtifactKind
  approved : List (Rule Artifact Site Failure)

/-- Select independently approved rules without tying rule identity or purpose
to a presentation facet. Both coding standards and convention families use
the same applicable-rule inspection and observed mismatch semantics. -/
def Assessment.violatesRules {Artifact Site Failure : Type} (assessment : Assessment Artifact Site Failure)
    (select : Rule Artifact Site Failure → Prop) : Prop :=
  ∃ rule ∈ assessment.approved, select rule ∧ rule.violated assessment.artifact

instance {Artifact Site Failure : Type} (assessment : Assessment Artifact Site Failure)
    (select : Rule Artifact Site Failure → Prop) [DecidablePred select] :
    Decidable (assessment.violatesRules select) := by
  unfold Assessment.violatesRules
  infer_instance

def Assessment.violates {Artifact Site Failure : Type} (assessment : Assessment Artifact Site Failure)
    (select : Facet → Bool) : Prop :=
  assessment.violatesRules (fun rule => select rule.facet = true)

instance {Artifact Site Failure : Type} (assessment : Assessment Artifact Site Failure) (select : Facet → Bool) :
    Decidable (assessment.violates select) := by
  unfold Assessment.violates
  infer_instance

def Assessment.violatesStyle {Artifact Site Failure : Type} (assessment : Assessment Artifact Site Failure)
    (select : Facet → Bool) : Prop :=
  assessment.kind = .sourceCode ∧ assessment.violates (fun facet => facet.isStyle && select facet)

instance {Artifact Site Failure : Type} (assessment : Assessment Artifact Site Failure) (select : Facet → Bool) :
    Decidable (assessment.violatesStyle select) := by
  unfold Assessment.violatesStyle
  infer_instance

end CWE.Conventions
