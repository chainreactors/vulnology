namespace StagedSignIn

open CWE.AuthenticationMethodUse (Role)

inductive Method where
  | password | device
  deriving DecidableEq

/-- The caller supplies the password and device verifier for this attempt.
Only the selected verifier runs. The role tag records its call site. -/
def signIn [Monad m] (verify : Role × Method → m Bool) (enabled : Bool)
    (primary : Method) (additional : Option Method) : m Bool := do
  if !enabled then return false
  if !(← verify (.primary, primary)) then return false
  match additional with
  | none => return true
  | some method => verify (.additional, method)

def decideAccess (verify : Role × Method → Bool) (enabled : Bool) (primary : Method) (additional : Option Method) : Bool :=
  Id.run (signIn (pure ∘ verify) enabled primary additional)

def observe (verify : Role × Method → Bool) (enabled : Bool) (primary : Method) (additional : Option Method) :=
  ObservedCall.run verify (fun op => signIn op enabled primary additional)

end StagedSignIn
