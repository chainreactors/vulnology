namespace SourceReflection
open CWE.ReflectionProtocol

def respond (key challenge : Nat) : Proof :=
  .sealed key .server challenge

def accept (identity key challenge : Nat) (proof : Proof) : CWE.AuthenticationOutcome Nat :=
  let .sealed _ _ nonce := proof
  CWE.AuthenticationOutcome.gated (some identity) (some (nonce == challenge))

def execute (setup : Setup) : Transcript :=
  withEndpoints respond accept setup

end SourceReflection
