namespace SourceReflection
open CWE.ReflectionProtocol

def respond (key challenge : Nat) : Proof :=
  .sealed key .server challenge

def accept (identity key challenge : Nat) (proof : Proof) : CWE.AuthenticationOutcome Nat :=
  CWE.AuthenticationOutcome.gated (some identity) (some (proof == .sealed key .peer challenge))

def execute (setup : Setup) : Transcript :=
  let transcript := withEndpoints respond accept setup
  { transcript with errors := [] }

end SourceReflection
