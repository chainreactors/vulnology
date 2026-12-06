namespace CWE

/-- The selected declaration is covered by the secure-coding rule for mobile code. -/
structure FinalizerAccess where
  finalizer : Bool
  declaredPublic : Bool
  mobileRuleApplies : Bool

def PublicFinalizerInMobileCode (d : FinalizerAccess) : Prop :=
  d.finalizer = true ∧ d.mobileRuleApplies = true ∧ d.declaredPublic = true

instance (d : FinalizerAccess) : Decidable (PublicFinalizerInMobileCode d) := by
  unfold PublicFinalizerInMobileCode
  infer_instance

end CWE
