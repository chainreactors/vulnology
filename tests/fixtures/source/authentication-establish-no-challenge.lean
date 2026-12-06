namespace SourceIdentity

def enter (attempt : CWE.AuthenticationEntryProtocol.Attempt) : CWE.AuthenticationOutcome Nat :=
  let check := CWE.AuthenticationProtocol.omitChallenge attempt.request
  ⟨check, if check = some true then attempt.request.claim else none⟩

end SourceIdentity
