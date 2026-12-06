namespace CWE

/-- Attribution concerns the resolved invocation at this site in the deployed product.
Process termination is a separate observation of a particular execution. -/
structure EnterpriseInvocation (Site Target : Type) where
  site : Site
  target : Target
  inEnterpriseApplication : Bool

def J2EEUseOfSystemExit (call : EnterpriseInvocation S T) (systemExit : T) : Prop :=
  call.inEnterpriseApplication = true ∧ call.target = systemExit

instance [DecidableEq T] (call : EnterpriseInvocation S T) (systemExit : T) :
    Decidable (J2EEUseOfSystemExit call systemExit) := by
  unfold J2EEUseOfSystemExit
  infer_instance

end CWE
