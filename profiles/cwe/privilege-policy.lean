/-! Executable grant protocol. Privilege identifiers are arbitrary naturals;
three distinguished rights are used by this example policy. Lists denote sets:
duplicates and order do not grant additional authority. -/
namespace CWE.PrivilegePolicy

inductive Capability where
  | read
  | modify
  | exportData
  deriving DecidableEq

def requiredRight : Capability → Nat
  | .read => 0
  | .modify => 1
  | .exportData => 2

abbrev Authorize := List Nat → Capability → Bool

def repaired (grants : List Nat) (capability : Capability) : Bool :=
  decide (requiredRight capability ∈ grants)

def unsafeSingle (grants : List Nat) (capability : Capability) : Bool :=
  if capability = .exportData ∧ 0 ∈ grants then true else repaired grants capability

def unsafePair (grants : List Nat) (capability : Capability) : Bool :=
  if capability = .exportData ∧ 0 ∈ grants ∧ 1 ∈ grants then true else repaired grants capability

end CWE.PrivilegePolicy
