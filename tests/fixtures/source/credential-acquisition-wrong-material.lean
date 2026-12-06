namespace SourceCredentialAcquisition
open CWE.CredentialAcquisitionProtocol

def execute (context : CWE.CredentialAcquisitionProtocol.Context) (plan : Plan) (history : List Audit) : Result × List Audit :=
  let result : Result :=
    if plan.index + 1 ≤ context.budget then
      match candidate context plan with
      | some credential => .obtained (credential + 1)
      | none => .error .unavailableInput
    else .error .budgetExceeded
  (result, history ++ [⟨plan.method, plan.index, context.budget, result.audit⟩])
end SourceCredentialAcquisition
