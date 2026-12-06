namespace SourceIdentity

def enter (attempt : CWE.AuthenticationEntryProtocol.Attempt) : CWE.AuthenticationOutcome Nat :=
  ⟨CWE.AuthenticationProtocol.repaired attempt.request, attempt.request.claim⟩

end SourceIdentity
