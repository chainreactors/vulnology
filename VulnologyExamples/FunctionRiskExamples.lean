import Vulnology.Mod.FunctionUse

/-! Executable input-copy protocol: the unbounded API accepts no size limit;
the bounded API accepts one, which callers can set incorrectly. Environments
supply arbitrary source lengths, and a terminating cell is always written. -/
namespace CWE.FunctionExamples

inductive API where
  | unbounded
  | bounded
  | absent
  deriving DecidableEq

structure Usage where
  capacity : Nat
  limit : Nat
  deriving DecidableEq

structure Plan where
  target : API
  usage : Usage
  deriving DecidableEq

structure Request where
  capacity : Nat
  sourceLength : Nat
  deriving DecidableEq

def written : API → Usage → Nat → Nat
  | .unbounded, _, source => source + 1
  | .bounded, usage, source => min source usage.limit + 1
  | .absent, _, _ => 0

abbrev contract : FunctionContract API Usage Nat Nat where
  admissible := fun function _ => function ≠ .absent
  environment := fun _ _ _ => True
  executes := fun function usage environment outcome => outcome = written function usage environment
  safe := fun _ usage _ outcome => outcome ≤ usage.capacity

theorem unbounded_inherent : contract.InherentlyDangerous .unbounded := by
  refine ⟨⟨⟨1, 0⟩, by decide⟩, ?_⟩
  intro usage _
  refine ⟨usage.capacity, usage.capacity + 1, trivial, rfl, ?_⟩
  change ¬ usage.capacity + 1 ≤ usage.capacity
  omega

theorem bounded_safe_use {usage : Usage} (limit : usage.limit < usage.capacity) : contract.SafeUse .bounded usage := by
  refine ⟨(by intro impossible; cases impossible), ⟨0, 1, trivial, by simp [written]⟩, ?_⟩
  intro environment outcome _ executed
  change outcome = min environment usage.limit + 1 at executed
  change outcome ≤ usage.capacity
  have bound := Nat.min_le_right environment usage.limit
  omega

theorem bounded_potential : contract.PotentiallyDangerous .bounded := by
  refine ⟨⟨⟨2, 1⟩, bounded_safe_use (by decide)⟩, ⟨⟨1, 2⟩, by decide, 1, 2, trivial, rfl, ?_⟩⟩
  change ¬ 2 ≤ 1
  decide

theorem bounded_not_inherent : ¬ contract.InherentlyDangerous .bounded :=
  potentiallyDangerous_excludes_inherentlyDangerous bounded_potential

theorem unbounded_not_potential : ¬ contract.PotentiallyDangerous .unbounded :=
  inherentlyDangerous_excludes_potentiallyDangerous unbounded_inherent

def unchecked (capacity : Nat) : Option Plan := some ⟨.unbounded, ⟨capacity, 0⟩⟩

def repaired (capacity : Nat) : Option Plan :=
  if capacity = 0 then none else some ⟨.bounded, ⟨capacity, capacity - 1⟩⟩

def badLimit (capacity : Nat) : Option Plan := some ⟨.bounded, ⟨capacity, capacity⟩⟩

structure Trace where
  target : API
  usage : Usage
  environment : Nat
  outcome : Nat
  deriving DecidableEq

/-- Execute the selected primitive and emit the actual result, rather than
using selection or a future plan as evidence that a call has occurred. -/
def execute (select : Nat → Option Plan) (request : Request) : Option Trace :=
  (select request.capacity).map fun plan =>
    ⟨plan.target, plan.usage, request.sourceLength, written plan.target plan.usage request.sourceLength⟩

abbrev invocations (run : Request → Option Trace) : FunctionUse Request API Usage Nat Nat where
  contract := contract
  inScope := fun _ => True
  invokes := fun request function usage environment outcome => run request = some ⟨function, usage, environment, outcome⟩

abbrev calls (select : Nat → Option Plan) := invocations (execute select)

theorem invocation_iff {select request function usage environment outcome} :
    (calls select).invokes request function usage environment outcome ↔
      select request.capacity = some ⟨function, usage⟩ ∧ environment = request.sourceLength ∧
        outcome = written function usage environment := by
  cases selected : select request.capacity with
  | none => simp [calls, invocations, execute, selected]
  | some plan =>
    constructor
    · intro invoked
      have actual : (⟨plan.target, plan.usage, request.sourceLength,
          written plan.target plan.usage request.sourceLength⟩ : Trace) = ⟨function, usage, environment, outcome⟩ := by
        exact Option.some.inj (by simpa [calls, invocations, execute, selected] using invoked)
      cases plan
      cases actual
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨same, rfl, rfl⟩
      have actual : plan = ⟨function, usage⟩ := Option.some.inj same
      cases actual
      simp [calls, invocations, execute, selected]

theorem unbounded_actual_call (request : Request) : (calls unchecked).ObservedCall request .unbounded :=
  ⟨⟨request.capacity, 0⟩, request.sourceLength, request.sourceLength + 1,
    rfl, (by intro impossible; cases impossible), trivial, rfl⟩

theorem unchecked_is_242 (request : Request) : UseOfInherentlyDangerousFunction (calls unchecked) request :=
  ⟨trivial, .unbounded, unbounded_actual_call request, unbounded_inherent⟩

theorem short_unbounded_call_is_safe : ¬ (calls unchecked).UnsafeCall ⟨4, 0⟩ := by
  rintro ⟨_, function, usage, environment, outcome, invoked, _, _, _, violated⟩
  rcases invocation_iff.mp invoked with ⟨selected, rfl, rfl⟩
  have plan : (⟨.unbounded, ⟨4, 0⟩⟩ : Plan) = ⟨function, usage⟩ := Option.some.inj selected
  cases plan
  exact violated (by decide)

theorem long_unbounded_call_unsafe : (calls unchecked).UnsafeCall ⟨1, 1⟩ :=
  ⟨trivial, .unbounded, ⟨1, 0⟩, 1, 2, rfl, by decide, trivial, rfl, by decide⟩

theorem repaired_selects_bounded {capacity : Nat} {plan : Plan} (selected : repaired capacity = some plan) :
    0 < capacity ∧ plan = ⟨.bounded, ⟨capacity, capacity - 1⟩⟩ := by
  unfold repaired at selected
  split at selected
  next => cases selected
  next nonzero =>
    have same := Option.some.inj selected
    exact ⟨Nat.pos_of_ne_zero nonzero, same.symm⟩

theorem repaired_excludes_242 (request : Request) : ¬ UseOfInherentlyDangerousFunction (calls repaired) request := by
  rintro ⟨_, function, ⟨usage, environment, outcome, invoked, _, _, _⟩, inherent⟩
  have selected := (invocation_iff.mp invoked).1
  have same := (repaired_selects_bounded selected).2
  cases same
  exact bounded_not_inherent inherent

theorem repaired_calls_safe (request : Request) : ¬ (calls repaired).UnsafeCall request := by
  rintro ⟨_, function, usage, environment, outcome, invoked, _, _, _, violated⟩
  rcases invocation_iff.mp invoked with ⟨selected, rfl, rfl⟩
  rcases repaired_selects_bounded selected with ⟨positive, same⟩
  cases same
  apply violated
  have limit : request.capacity - 1 < request.capacity := by omega
  exact (bounded_safe_use limit).2.2 _ _ trivial rfl

theorem safe_use_still_676 : UseOfPotentiallyDangerousFunction (calls repaired) ⟨4, 0⟩ :=
  ⟨trivial, .bounded, ⟨⟨4, 3⟩, 0, 1, rfl, by decide, trivial, rfl⟩, bounded_potential⟩

theorem bad_limit_is_676 : UseOfPotentiallyDangerousFunction (calls badLimit) ⟨1, 1⟩ :=
  ⟨trivial, .bounded, ⟨⟨1, 1⟩, 1, 2, rfl, by decide, trivial, rfl⟩, bounded_potential⟩

theorem bad_limit_is_unsafe : (calls badLimit).UnsafeCall ⟨1, 1⟩ :=
  ⟨trivial, .bounded, ⟨1, 1⟩, 1, 2, rfl, by decide, trivial, rfl, by decide⟩

theorem no_call_no_242 (request : Request) : ¬ UseOfInherentlyDangerousFunction (calls (fun _ => none)) request := by
  rintro ⟨_, _, ⟨_, _, _, impossible, _⟩, _⟩
  cases impossible

theorem no_call_no_676 (request : Request) : ¬ UseOfPotentiallyDangerousFunction (calls (fun _ => none)) request := by
  rintro ⟨_, _, ⟨_, _, _, impossible, _⟩, _⟩
  cases impossible

def wrongResult : FunctionUse Request API Usage Nat Nat :=
  { calls unchecked with invokes := fun request function usage environment outcome =>
    function = .unbounded ∧ usage = ⟨request.capacity, 0⟩ ∧ environment = request.sourceLength ∧ outcome = 0 }

theorem call_must_match_execution : ¬ UseOfInherentlyDangerousFunction wrongResult ⟨4, 0⟩ := by
  rintro ⟨_, function, ⟨usage, environment, outcome, ⟨rfl, rfl, rfl, rfl⟩, _, _, executed⟩, _⟩
  cases executed

def noUses : FunctionContract API Usage Nat Nat := { contract with admissible := fun _ _ => False }

theorem no_use_not_inherent (function) : ¬ noUses.InherentlyDangerous function := by
  rintro ⟨⟨_, impossible⟩, _⟩
  exact impossible

theorem no_use_not_potential (function) : ¬ noUses.PotentiallyDangerous function := by
  rintro ⟨⟨_, impossible, _⟩, _⟩
  exact impossible

def noEnvironments : FunctionContract API Usage Nat Nat := { contract with environment := fun _ _ _ => False }

theorem no_execution_not_potential (function) : ¬ noEnvironments.PotentiallyDangerous function := by
  rintro ⟨⟨_, _, ⟨_, _, impossible, _⟩, _⟩, _⟩
  exact impossible

theorem no_execution_not_inherent : ¬ noEnvironments.InherentlyDangerous .unbounded := by
  rintro ⟨_, all⟩
  rcases all ⟨1, 0⟩ (by intro impossible; cases impossible) with ⟨_, _, impossible, _⟩
  exact impossible

abbrev bothCalls : FunctionUse Request API Usage Nat Nat where
  contract := contract
  inScope := fun _ => True
  invokes := fun request function usage environment outcome =>
    (calls unchecked).invokes request function usage environment outcome ∨
      (calls repaired).invokes request function usage environment outcome

theorem different_targets_can_have_both_classifications :
    UseOfInherentlyDangerousFunction bothCalls ⟨4, 0⟩ ∧
      UseOfPotentiallyDangerousFunction bothCalls ⟨4, 0⟩ :=
  ⟨⟨trivial, .unbounded, ⟨⟨4, 0⟩, 0, 1, Or.inl rfl, by decide, trivial, rfl⟩, unbounded_inherent⟩,
    ⟨trivial, .bounded, ⟨⟨4, 3⟩, 0, 1, Or.inr rfl, by decide, trivial, rfl⟩, bounded_potential⟩⟩

abbrev fixedSource : FunctionContract API Usage Nat Nat :=
  { contract with environment := fun _ _ source => source = 0 }

theorem restricted_source_safe_use : fixedSource.SafeUse .unbounded ⟨1, 0⟩ := by
  refine ⟨by decide, ⟨0, 1, rfl, rfl⟩, ?_⟩
  intro environment outcome allowed executed
  have zero : environment = 0 := allowed
  subst environment
  subst outcome
  decide

theorem approved_environment_changes_guarantee : ¬ fixedSource.InherentlyDangerous .unbounded :=
  safeUse_excludes_inherentDanger restricted_source_safe_use

def selectedOnly : FunctionUse Request API Usage Nat Nat :=
  { calls unchecked with invokes := fun _ _ _ _ _ => False }

theorem selection_is_not_execution :
    unchecked 4 = some ⟨.unbounded, ⟨4, 0⟩⟩ ∧ ¬ UseOfInherentlyDangerousFunction selectedOnly ⟨4, 0⟩ := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, _, ⟨_, _, _, impossible, _⟩, _⟩
  cases impossible

end CWE.FunctionExamples
