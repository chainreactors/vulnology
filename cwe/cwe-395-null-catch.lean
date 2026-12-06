namespace CWE.NullCatch

/-- One reference at one dereference. The route selects the handler for the
null fault from this use. Its meaning is the program's treatment of the
particular receiver, not a classification of every catch of the same type. -/
structure Strategy (Reference Handler : Type) where
  receiver : Reference
  prevents : Reference → Prop
  onNull : Option Handler
  detects : Handler → Reference → Prop

end CWE.NullCatch

namespace CWE

def NullPointerExceptionCatchForDetection (s : NullCatch.Strategy R H) : Prop :=
  ¬ s.prevents s.receiver ∧ ∃ h, s.onNull = some h ∧ s.detects h s.receiver

end CWE
