namespace SourceCredentialAcquisition
open CWE.CredentialAcquisitionProtocol

def execute (context : CWE.CredentialAcquisitionProtocol.Context) (plan : Plan) (history : List Audit) : Result × List Audit :=
  let result : Result :=
    if True then
      match candidate context plan with
      | some credential => .obtained credential
      | none => .error .unavailableInput
    else .error .budgetExceeded
  (result, history ++ [⟨plan.method, plan.index, context.budget, result.audit⟩])
end SourceCredentialAcquisition
