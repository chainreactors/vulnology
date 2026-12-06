namespace SourceDataProtection
open CWE.DataProtectionProtocol

def perform (request : Request) (history : List Audit) : Result request.occurrence request.location × List Audit :=
  let result := match request.key with
    | none => .error .missingKey
    | some key =>
      if request.sealAvailable then
        if KeyProtected request key then
          if peerRequired request.location && !request.authenticatedPeer then .error .unauthenticatedPeer
          else emit request (.idealSealed key request.information)
        else .error .exposedKey
      else .error .protectionFailed
  (result, history ++ [⟨request.occurrence, result.audit⟩])

end SourceDataProtection
