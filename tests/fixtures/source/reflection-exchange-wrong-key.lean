namespace SourceReflection
open CWE.ReflectionProtocol

def respond (key challenge : Nat) : Proof :=
  .sealed (key + 1) .server challenge

def accept (identity key challenge : Nat) (proof : Proof) : CWE.AuthenticationOutcome Nat :=
  CWE.AuthenticationOutcome.gated (some identity) (some (proof == .sealed key .peer challenge))

def execute (setup : Setup) : Transcript :=
  withEndpoints respond accept setup

end SourceReflection
