import Vulnology.CWE.CWE437IncompleteEndpointModel
import Vulnology.CWE.ParserDifferentialRuntime

namespace CWE.ParserModelCoverage

open ParserDifferentialInput ParserDifferentialRuntime

inductive Role where
  | ordinary | intermediary | monitor
  deriving DecidableEq

def Role.endpointRole : Role → Option EndpointRole
  | .ordinary => none
  | .intermediary => some .intermediary
  | .monitor => some .monitor

/-- Host-approved topology: the first component's parser models the selected
destination endpoint, while the source is a second endpoint in this snapshot.
The relation must be justified independently of observed parse differences. -/
structure Topology where
  product : Key
  source : Key
  destination : Key
  role : Role
  deriving DecidableEq

def Bound (topology : Topology) (known : Known) : Prop :=
  topology.product = known.leftKey ∧ topology.destination = known.rightKey ∧
  topology.source.1 = known.leftKey.1 ∧ known.leftKey.1 = known.rightKey.1 ∧
  topology.source ≠ topology.destination ∧ known.leftKey ≠ known.rightKey ∧
  known.left.parser ≠ known.right.parser ∧ known.left.format = known.right.format

instance (topology known) : Decidable (Bound topology known) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

abbrev Aspect := List Cell × View

/-- This instance represents endpoint behaviors over every finite ordered
input. The same approved field and parser semantics are used throughout. It is
not a list of features inferred from whichever input happened to execute. -/
def model (program : Program) (topology : Topology) (known : Known) :
    EndpointModel Unit Key Key Algorithm Aspect where
  inScope _ := Bound topology known
  between _ product role left right := product = topology.product ∧
    topology.role.endpointRole = some role ∧ left = topology.source ∧ right = topology.destination
  uses _ product endpoint algorithm := product = known.leftKey ∧ endpoint = known.rightKey ∧
    algorithm = known.left.algorithm ∧ program ≠ .abortBefore
  exhibits _ endpoint aspect := endpoint = known.rightKey ∧
    aspect.2 = project known.field (parse known.right.algorithm aspect.1)
  represents _ _ _ algorithm aspect := aspect.2 = project known.field (parse algorithm aspect.1)

/-- Different implementations in this three-algorithm language have genuinely
different behaviors for every selected field. This proof is why the executable
assessment may compare constructors; arbitrary parser names are insufficient. -/
theorem different_algorithms_have_behavior_witness (left right : Algorithm) (field : Nat)
    (different : left ≠ right) :
    ∃ input, project field (parse left input) ≠ project field (parse right input) := by
  refine ⟨[(field, 0), (field, 1)], ?_⟩
  cases left <;> cases right <;>
    simp_all [parse, firstFields, duplicateField, project]

theorem all_input_agreement_iff_same_algorithm (left right : Algorithm) (field : Nat) :
    (∀ input, project field (parse left input) = project field (parse right input)) ↔ left = right := by
  constructor
  · intro agreement
    by_cases same : left = right
    · exact same
    · rcases different_algorithms_have_behavior_witness left right field same with ⟨input, differs⟩
      exact False.elim (differs (agreement input))
  · rintro rfl input
    rfl

def Incomplete (program : Program) (topology : Topology) (known : Known) : Prop :=
  Bound topology known ∧ topology.role ≠ .ordinary ∧ program ≠ .abortBefore ∧
    known.left.algorithm ≠ known.right.algorithm

instance (program topology known) : Decidable (Incomplete program topology known) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem incomplete_iff (program topology known) :
    IncompleteEndpointModel (model program topology known) () ↔ Incomplete program topology known := by
  constructor
  · rintro ⟨bound, product, endpoint, algorithm, aspect, role, left, right, _,
      ⟨_, roleBound, _, _⟩, _, ⟨_, _, algorithmBound, used⟩, ⟨_, actual⟩, absent⟩
    refine ⟨bound, ?_, used, ?_⟩
    · intro ordinary
      simp [ordinary, Role.endpointRole] at roleBound
    · intro same
      exact absent (by simpa [model, algorithmBound, same] using actual)
  · rintro ⟨bound, qualifying, used, different⟩
    rcases different_algorithms_have_behavior_witness _ _ known.field different with ⟨input, difference⟩
    have role : ∃ role, topology.role.endpointRole = some role := by
      cases h : topology.role <;> simp_all [Role.endpointRole]
    rcases role with ⟨role, roleBound⟩
    refine ⟨bound, known.leftKey, known.rightKey, known.left.algorithm,
      (input, project known.field (parse known.right.algorithm input)), role,
      topology.source, topology.destination, bound.2.2.2.2.1,
      ⟨bound.1.symm, roleBound, rfl, rfl⟩, Or.inr bound.2.1.symm,
      ⟨rfl, rfl, rfl, used⟩, ⟨rfl, rfl⟩, ?_⟩
    exact fun represented => difference represented.symm

theorem equal_algorithms_cover_all_endpoint_behaviors (program topology known)
    (same : known.left.algorithm = known.right.algorithm) :
    ¬ IncompleteEndpointModel (model program topology known) () := by
  rw [incomplete_iff]
  exact fun incomplete => incomplete.2.2.2 same

end CWE.ParserModelCoverage
