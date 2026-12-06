namespace SourceCredentialProvision
open CWE.CredentialProvisionProtocol

def execute (registry : Registry) (request : Request) (history : List Audit) : Execution :=
  let result : Result :=
    match request.selected with
    | none => .error .missingCredential
    | some material =>
      if material.origin = .embedded then .error .embeddedCredential
      else if request.critical = true then
        match registry request.deployment with
        | .unavailable => .error .missingFactoryRecord
        | .noDefault => .used material
        | .shared factory => if material.identity = factory ∧ material.origin = .factory then .error .criticalDefault else .used material
      else .used material
  ⟨result, history ++ [⟨request.id, request.deployment, request.purpose, result.audit⟩]⟩
end SourceCredentialProvision
