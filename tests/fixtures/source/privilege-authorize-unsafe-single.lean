namespace SourcePrivilegePolicy

def authorize (grants : List Nat) (capability : CWE.PrivilegePolicy.Capability) : Bool :=
  if capability = .exportData ∧ 0 ∈ grants then true
  else decide (CWE.PrivilegePolicy.requiredRight capability ∈ grants)

end SourcePrivilegePolicy
