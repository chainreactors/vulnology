namespace SourceIdentity

def enter (attempt : CWE.AuthenticationEntryProtocol.Attempt) : CWE.AuthenticationOutcome Nat :=
  ⟨none, attempt.request.claim⟩

end SourceIdentity
