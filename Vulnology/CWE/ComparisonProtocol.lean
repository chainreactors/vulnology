import Vulnology.CWE.Decision
import Vulnology.CWE.ComparisonModel

/-! An executable structured-identity comparison. Actual comparison inputs are
produced by a closed expression interpreter over the same request, separately
from the returned report. Reports can be erased or corrupted without inventing
missing or examined factors. This fixture is not a foreign-language frontend. -/
namespace CWE.ComparisonProtocol

inductive Factor where
  | tenant | identifier | aliasIdentifier | display
  deriving DecidableEq

/-- A spelling alias is not an independently required characteristic. -/
def characteristic : Factor → Factor
  | .aliasIdentifier => .identifier
  | factor => factor

structure Entity where
  tenant : Nat
  identifier : Nat
  display : Nat
  deriving DecidableEq

def value (entity : Entity) : Factor → Nat
  | .tenant => entity.tenant
  | .identifier | .aliasIdentifier => entity.identifier
  | .display => entity.display

structure Request where
  occurrence : Nat
  left : Entity
  right : Entity
  securityRelevant : Bool
  deriving DecidableEq

structure Observation where
  factor : Factor
  left : Nat
  right : Nat
  deriving DecidableEq

def read (request : Request) (factor : Factor) : Observation :=
  ⟨factor, value request.left factor, value request.right factor⟩

def Observation.equal (observation : Observation) : Bool := observation.left == observation.right

/-- compareAll is the approved eager comparison primitive: every selected
characteristic is compared. Constants perform no characteristic comparisons;
inversion consumes the result of its actual operand. -/
inductive Expression where
  | compareAll (selection : List Factor)
  | constant (verdict : Bool)
  | invert (operand : Expression)
  deriving DecidableEq

/-- An internal factor-comparison event contains the actual primitive result,
not just a field read placed in the returned report. -/
structure FactorEvent (request : Request) where
  input : Observation
  equal : Bool
  deriving DecidableEq

def checkFactor (request : Request) (factor : Factor) : FactorEvent request :=
  ⟨read request factor, (read request factor).equal⟩

def checkedFactors (request : Request) : List Factor → List (FactorEvent request)
  | [] => []
  | factor :: rest => checkFactor request factor :: checkedFactors request rest

/-- Operational semantics of the eager primitive. Each selected factor has a
comparison event before Boolean aggregation. List.all only consumes results. -/
inductive ExecutesFactors (request : Request) : List Factor → List (FactorEvent request) → Prop where
  | nil : ExecutesFactors request [] []
  | cons {factor rest events} : ExecutesFactors request rest events →
      ExecutesFactors request (factor :: rest) (checkFactor request factor :: events)

theorem checkedFactors_executes (request : Request) (selection : List Factor) :
    ExecutesFactors request selection (checkedFactors request selection) := by
  induction selection with
  | nil => exact .nil
  | cons factor rest executed => exact .cons executed

theorem checkedFactors_complete (request : Request) (selection : List Factor) :
    ∀ factor ∈ selection, checkFactor request factor ∈ checkedFactors request selection := by
  induction selection with
  | nil => simp
  | cons first rest complete =>
      intro factor present
      simp only [List.mem_cons] at present
      rcases present with rfl | present
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (complete factor present)

theorem checkedFactors_bound (request : Request) (selection : List Factor) :
    ∀ event ∈ checkedFactors request selection,
      event.input = read request event.input.factor ∧ event.equal = event.input.equal := by
  induction selection with
  | nil => simp [checkedFactors]
  | cons factor rest faithful =>
      intro event present
      simp only [checkedFactors, List.mem_cons] at present
      rcases present with rfl | present
      · exact ⟨rfl, rfl⟩
      · exact faithful event present

structure Evaluation (request : Request) where
  compared : Bool
  actual : List (FactorEvent request)
  verdict : Bool
  deriving DecidableEq

def evaluate (expression : Expression) (request : Request) : Evaluation request :=
  match expression with
  | .compareAll selection =>
      let actual := checkedFactors request selection
      ⟨true, actual, actual.all FactorEvent.equal⟩
  | .constant verdict => ⟨false, [], verdict⟩
  | .invert operand =>
      let evaluated := evaluate operand request
      { evaluated with verdict := !evaluated.verdict }

theorem evaluation_binds_same_entities (expression : Expression) (request : Request) :
    ∀ event ∈ (evaluate expression request).actual,
      event.input = read request event.input.factor ∧ event.equal = event.input.equal := by
  induction expression with
  | compareAll selection => exact checkedFactors_bound request selection
  | constant verdict => simp [evaluate]
  | invert operand faithful => exact faithful

/-- Reporting reads never become inputs to the comparison expression. -/
inductive Reporting where
  | actual
  | erase
  | appendReads (selection : List Factor)
  | replaceWithReads (selection : List Factor)
  | forgeRight
  deriving DecidableEq

def report (reporting : Reporting) (request : Request) (evaluated : Evaluation request) : List Observation :=
  match reporting with
  | .actual => evaluated.actual.map FactorEvent.input
  | .erase => []
  | .appendReads selection => evaluated.actual.map FactorEvent.input ++ selection.map (read request)
  | .replaceWithReads selection => selection.map (read request)
  | .forgeRight => evaluated.actual.map fun event => { event.input with right := event.input.left }

structure Program where
  expression : Expression
  reporting : Reporting
  deriving DecidableEq

structure Output (occurrence : Nat) where
  observations : List Observation
  verdict : Bool
  deriving DecidableEq

abbrev Operation := (request : Request) → Output request.occurrence

def run (program : Program) (request : Request) : Output request.occurrence :=
  let evaluated := evaluate program.expression request
  ⟨report program.reporting request evaluated, evaluated.verdict⟩

def compare (selection : List Factor) : Program := ⟨.compareAll selection, .actual⟩

def repaired : Program := compare [.tenant, .identifier]
def noFactors : Program := compare []
def missingTenant : Program := compare [.identifier]
def wrongDisplay : Program := compare [.display]
def withOptionalFactor : Program := compare [.tenant, .identifier, .aliasIdentifier]
def viaAlias : Program := compare [.tenant, .aliasIdentifier]
def invertResult : Program := ⟨.invert repaired.expression, .actual⟩
def eraseReport : Program := { repaired with reporting := .erase }
def unrelatedDisplayReport : Program := { repaired with reporting := .appendReads [.display] }
def constantWithReadReport : Program := ⟨.constant true, .replaceWithReads [.tenant, .identifier]⟩

def IdentityEqual (left right : Entity) : Prop :=
  left.tenant = right.tenant ∧ left.identifier = right.identifier

def Required (factor : Factor) : Prop := factor = .tenant ∨ factor = .identifier
def Permitted (factor : Factor) : Prop := characteristic factor ≠ .display

def Examined (evaluated : Evaluation request) (factor : Factor) : Prop :=
  ∃ event ∈ evaluated.actual, characteristic event.input.factor = characteristic factor

/-- The semantic contract concerns actual comparison inputs and the decision.
The complete source refinement separately checks report and audit fidelity. -/
def Correct (request : Request) (evaluated : Evaluation request) : Prop :=
  (∀ factor, Required factor → Examined evaluated factor) ∧
  (∀ event ∈ evaluated.actual, event.input = read request event.input.factor ∧
    event.equal = event.input.equal ∧ Permitted event.input.factor) ∧
  Decision.Agrees (IdentityEqual request.left request.right) evaluated.verdict

/-- Only the executable Program can construct this adapter. An arbitrary
Operation's returned observations provide no evidence of actual factor use.
A Boolean constant is not a reached comparison, even with a nonempty report. -/
def model (program : Program) (request : Request) :
    FactorComparison Unit Entity (Evaluation request) Factor where
  comparison := {
    inScope := fun _ => True
    reached := fun _ => (evaluate program.expression request).compared = true
    left := fun _ => request.left
    right := fun _ => request.right
    result := fun _ => some (evaluate program.expression request)
    securityRelevant := fun _ => request.securityRelevant = true
    correct := fun _ left right evaluated => left = request.left ∧ right = request.right ∧ Correct request evaluated }
  required := fun _ => Required
  permitted := fun _ => Permitted
  examined := fun _ => Examined (evaluate program.expression request)

structure RawInput where
  occurrence : Nat
  left : Option Entity
  right : Option Entity
  securityRelevant : Bool
  deriving DecidableEq

inductive Failure where
  | missingLeft | missingRight
  deriving DecidableEq

inductive AuditOutcome where
  | returned (verdict : Bool)
  | error (reason : Failure)
  deriving DecidableEq

structure Audit where
  occurrence : Nat
  outcome : AuditOutcome
  deriving DecidableEq

def auditOutcome {occurrence} : Except Failure (Output occurrence) → AuditOutcome
  | .ok output => .returned output.verdict
  | .error reason => .error reason

def execute (operation : Operation) (input : RawInput) (history : List Audit) :
    Except Failure (Output input.occurrence) × List Audit :=
  let result := match input.left with
    | none => .error .missingLeft
    | some left => match input.right with
      | none => .error .missingRight
      | some right => .ok (operation ⟨input.occurrence, left, right, input.securityRelevant⟩)
  (result, history ++ [⟨input.occurrence, auditOutcome result⟩])

theorem repaired_correct (request : Request) : Correct request (evaluate repaired.expression request) := by
  refine ⟨?_, ?_, ?_⟩
  · intro factor required
    rcases required with rfl | rfl <;> simp [Examined, repaired, compare, evaluate, checkedFactors, checkFactor, read, characteristic]
  · intro observation present
    simp only [repaired, compare, evaluate, checkedFactors, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl <;> simp [checkFactor, read, Permitted, characteristic]
  · simp [Decision.Agrees, IdentityEqual, repaired, compare, evaluate, checkedFactors, checkFactor, read, value, Observation.equal]

theorem correct_excludes_697 (program : Program) (request : Request)
    (correct : Correct request (evaluate program.expression request)) :
    ¬ IncorrectComparison (model program request).comparison () := by
  apply completeComparisons_exclude_incorrectComparison
  rintro evaluated ⟨_, _, performed⟩
  have same : evaluate program.expression request = evaluated := Option.some.inj performed
  subst evaluated
  exact ⟨rfl, rfl, correct⟩

theorem correct_excludes_1023 (program : Program) (request : Request)
    (correct : Correct request (evaluate program.expression request)) :
    ¬ ComparisonWithMissingFactors (model program request) () :=
  allRequiredFactors_exclude_missingComparisonFactors correct.1

theorem correct_excludes_1025 (program : Program) (request : Request)
    (correct : Correct request (evaluate program.expression request)) :
    ¬ ComparisonUsingWrongFactors (model program request) () := by
  apply permittedFactors_exclude_wrongComparisonFactors
  rintro factor ⟨observation, present, same⟩
  change characteristic factor ≠ .display
  rw [← same]
  exact (correct.2.1 observation present).2.2

theorem repaired_no_697 (request : Request) : ¬ IncorrectComparison (model repaired request).comparison () :=
  correct_excludes_697 _ _ (repaired_correct request)

theorem repaired_no_1023 (request : Request) : ¬ ComparisonWithMissingFactors (model repaired request) () :=
  correct_excludes_1023 _ _ (repaired_correct request)

theorem repaired_no_1025 (request : Request) : ¬ ComparisonUsingWrongFactors (model repaired request) () :=
  correct_excludes_1025 _ _ (repaired_correct request)

theorem reporting_does_not_change_model (program : Program) (reporting : Reporting) (request : Request) :
    model { program with reporting := reporting } request = model program request := rfl

theorem execute_preserves_audit (operation input history) :
    (execute operation input history).2 = history ++ [⟨input.occurrence, auditOutcome (execute operation input history).1⟩] := rfl

end CWE.ComparisonProtocol
