import Vulnology.CWE.PasswordRequirementModel

/-! An executable approved minimum-length/compromised-list policy. These are
the chosen fixture's requirements, not a universal definition of password
strength. Production strength/eligibility policies and list freshness remain
host obligations. Every rejection retains a precise audit result. -/
namespace CWE.PasswordRequirementProtocol

abbrev Password := List Nat

structure Policy where
  minimum : Nat
  compromised : List Password
  deriving DecidableEq

def Strong (policy : Policy) (password : Password) : Prop :=
  policy.minimum ≤ password.length ∧ password ∉ policy.compromised

inductive Result where
  | accepted | tooShort | compromised
  deriving DecidableEq

def repaired (policy : Policy) (password : Password) : Result :=
  if policy.minimum ≤ password.length then
    if password ∈ policy.compromised then .compromised else .accepted
  else .tooShort

def lengthOnly (policy : Policy) (password : Password) : Result :=
  if policy.minimum ≤ password.length then .accepted else .tooShort

structure Audit where
  minimum : Nat
  length : Nat
  result : Result
  deriving DecidableEq

def execute (policy : Policy) (password : Password) (history : List Audit) : Result × List Audit :=
  let result := repaired policy password
  (result, history ++ [⟨policy.minimum, password.length, result⟩])

def model (check : Policy → Password → Result) : PasswordRequirements Policy Password where
  inScope := fun _ => True
  reached := fun _ => True
  required := fun _ => True
  eligible := fun _ _ => True
  allows := fun policy password => check policy password == .accepted
  strong := Strong

theorem repaired_accepted_iff (policy password) : repaired policy password = .accepted ↔ Strong policy password := by
  by_cases length : policy.minimum ≤ password.length <;>
    by_cases leaked : password ∈ policy.compromised <;>
      simp [repaired, Strong, length, leaked]

theorem repaired_enforces (policy) : (model repaired).EnforcesStrength policy := by
  intro password _
  refine ⟨repaired policy password == .accepted, rfl, ?_⟩
  intro accepted
  exact (repaired_accepted_iff policy password).mp (beq_iff_eq.mp accepted)

theorem repaired_excludes (policy) : ¬ WeakPasswordRequirements (model repaired) policy :=
  enforcedPasswordStrength_excludes_weakRequirements (repaired_enforces policy)

end CWE.PasswordRequirementProtocol
