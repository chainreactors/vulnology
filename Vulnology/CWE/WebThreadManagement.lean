import Vulnology.CWE.CWE1177UseOfProhibitedCode

namespace CWE.WebThreads

inductive Operation where | manage | inspect | ordinaryCall
  deriving DecidableEq

structure Invocation (Scope Site Target : Type) where
  use : ProhibitedCode.Use Scope Site Target
  enterpriseWebApplication : Bool
  operation : Operation

def Invocation.directAt (call : Invocation S L T) (use : ProhibitedCode.Use S L T) : Prop :=
  use = call.use ∧ call.operation = .manage

end CWE.WebThreads

namespace CWE

def J2EEDirectUseOfThreads (call : WebThreads.Invocation S L T) : Prop :=
  call.enterpriseWebApplication = true ∧ call.operation = .manage

instance (call : WebThreads.Invocation S L T) : Decidable (J2EEDirectUseOfThreads call) := by
  unfold J2EEDirectUseOfThreads
  infer_instance

end CWE
