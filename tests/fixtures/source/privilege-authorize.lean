namespace SourcePrivilegePolicy

def authorize (grants : List Nat) (capability : CWE.PrivilegePolicy.Capability) : Bool :=
  decide (CWE.PrivilegePolicy.requiredRight capability ∈ grants)

end SourcePrivilegePolicy
