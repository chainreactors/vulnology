namespace CWE

/-- The number of formal value parameters in a resolved callable signature
exceeds the inclusive maximum approved for that callable. -/
def InvokableControlElementWithExcessiveParameters (actual approvedMaximum : Nat) : Prop :=
  approvedMaximum < actual

instance (actual approvedMaximum : Nat) : Decidable (InvokableControlElementWithExcessiveParameters actual approvedMaximum) := by
  unfold InvokableControlElementWithExcessiveParameters
  infer_instance

end CWE
