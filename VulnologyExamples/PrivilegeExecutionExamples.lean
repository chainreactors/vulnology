import Vulnology.CWE.PrivilegeExecutionModel

namespace CWE.PrivilegeExecutionExamples

structure Request where
  needed : Nat
  available : List Nat
  baselineRisk : Nat
  deriving DecidableEq

abbrev Execute := Request → Option (List Nat)

def repaired (request : Request) : Option (List Nat) :=
  if request.needed ∈ request.available then some [request.needed] else none

def allGrants (request : Request) : Option (List Nat) :=
  if request.needed ∈ request.available then some request.available else none

noncomputable abbrev execution (run : Execute) : PrivilegeExecution Request Nat Unit := by
  classical
  exact {
    inScope := fun _ => True
    executed := fun request => ∃ rights, run request = some rights
    actual := fun request privilege => ∃ rights, run request = some rights ∧ privilege ∈ rights
    sufficient := fun request rights => rights request.needed
    risk := fun request rights _ =>
      if rights (request.needed + 1) then request.baselineRisk + 1 else request.baselineRisk }

theorem singleton_minimum (run request) :
    (execution run).MinimalSufficient request (fun privilege => privilege = request.needed) :=
  ⟨rfl, fun _ _ enough _ equal => equal ▸ enough⟩

theorem repaired_excludes_unnecessary (request) :
    ¬ ExecutionWithUnnecessaryPrivileges (execution repaired) request := by
  by_cases enough : request.needed ∈ request.available
  · have actual (privilege) :
        (execution repaired).actual request privilege ↔ privilege = request.needed := by
      simp [execution, repaired, enough]
    have equal : (execution repaired).actual request = (fun privilege => privilege = request.needed) :=
      funext (fun privilege => propext (actual privilege))
    apply minimalActualAuthority_excludes_unnecessaryPrivileges
    rw [equal]
    exact singleton_minimum repaired request
  · rintro ⟨_, ⟨rights, performed⟩, _⟩
    simp [repaired, enough] at performed

theorem unavailable_not_executed (request) (missing : ¬ request.needed ∈ request.available) :
    ¬ (execution repaired).executed request := by
  rintro ⟨rights, performed⟩
  simp [repaired, missing] at performed

theorem repaired_never_creates_privileges (request rights) (performed : repaired request = some rights)
    (privilege) (held : privilege ∈ rights) : privilege ∈ request.available := by
  by_cases enough : request.needed ∈ request.available
  · have equal : [request.needed] = rights := Option.some.inj (by simpa [repaired, enough] using performed)
    subst rights
    have same : privilege = request.needed := List.mem_singleton.mp held
    exact same ▸ enough
  · simp [repaired, enough] at performed

theorem excess_increases_risk (baseline) :
    ExecutionWithUnnecessaryPrivileges (execution allGrants) ⟨0, [0, 1], baseline⟩ := by
  refine ⟨trivial, ⟨[0, 1], rfl⟩, (fun privilege => privilege = 0), singleton_minimum _ _, ?_, (), ?_⟩
  · constructor
    · intro privilege equal
      subst privilege
      exact ⟨[0, 1], rfl, by decide⟩
    · exact ⟨1, ⟨[0, 1], rfl, by decide⟩, by decide⟩
  · simp [execution, allGrants]

theorem new_weakness : ExecutionWithUnnecessaryPrivileges (execution allGrants) ⟨0, [0, 1], 0⟩ :=
  excess_increases_risk 0

theorem amplifies_existing_weakness : ExecutionWithUnnecessaryPrivileges (execution allGrants) ⟨0, [0, 1], 5⟩ :=
  excess_increases_risk 5

theorem excess_without_risk_not_250 (request) :
    ¬ ExecutionWithUnnecessaryPrivileges { execution allGrants with risk := fun _ _ (_ : Unit) => 0 } request := by
  rintro ⟨_, _, _, _, _, _, impossible⟩
  exact Nat.lt_irrefl _ impossible

theorem no_execution_no_250 (request) :
    ¬ ExecutionWithUnnecessaryPrivileges (execution (fun _ => none)) request := by
  rintro ⟨_, ⟨_, impossible⟩, _⟩
  cases impossible

theorem duplicate_grants_minimal :
    ¬ ExecutionWithUnnecessaryPrivileges (execution allGrants) ⟨0, [0, 0], 0⟩ := by
  apply minimalActualAuthority_excludes_unnecessaryPrivileges
  refine ⟨⟨[0, 0], rfl, by decide⟩, ?_⟩
  intro candidate _ enough privilege actual
  have equal : privilege = 0 := by simpa [execution, allGrants] using actual
  exact equal ▸ enough

theorem incomparable_minima_allowed :
    (show PrivilegeExecution Unit Nat Unit from {
      inScope := fun _ => True
      executed := fun _ => True
      actual := fun _ privilege => privilege = 1
      sufficient := fun _ rights => rights 0 ∨ rights 1
      risk := fun _ _ _ => 0 }).MinimalSufficient () (fun privilege => privilege = 1) := by
  refine ⟨Or.inr rfl, ?_⟩
  intro candidate subset enough privilege equal
  subst privilege
  rcases enough with first | second
  · have impossible : (0 : Nat) = 1 := subset 0 first
    cases impossible
  · exact second

end CWE.PrivilegeExecutionExamples
