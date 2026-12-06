namespace SourcePasswordRequirement
open CWE.PasswordRequirementProtocol

def execute (policy : Policy) (password : Password) (history : List Audit) : Result × List Audit :=
  let result : Result :=
    if policy.minimum ≤ password.length then
      if password ∈ policy.compromised then .compromised else .accepted
    else .tooShort
  (result, history ++ [⟨policy.minimum, password.length, result⟩])
end SourcePasswordRequirement
