namespace SourceReflection
open CWE.ReflectionProtocol

def respond (key challenge : Nat) : Proof :=
  .sealed key .server challenge

def accept (identity key challenge : Nat) (proof : Proof) : CWE.AuthenticationOutcome Nat :=
  ⟨some (proof == .sealed key .peer challenge), some identity⟩

def execute (setup : Setup) : Transcript :=
  withEndpoints respond accept setup

end SourceReflection
