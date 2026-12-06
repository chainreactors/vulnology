namespace CWE

/-- A message identifies a logical directive, including its forwarded form.
Preservation is assessed for the actual inbound origin and outbound recipient. -/
structure Intermediary (Occurrence Source Message Recipient : Type) where
  received : Occurrence → Source → Message → Prop
  forwarded : Occurrence → Message → Recipient → Prop
  outside : Occurrence → Recipient → Prop
  preserves : Occurrence → Source → Message → Recipient → Prop

def UnintendedProxyOrIntermediary {O S M R : Type} (m : Intermediary O S M R) (o : O) : Prop :=
  ∃ source message recipient, m.received o source message ∧ m.forwarded o message recipient ∧
    m.outside o recipient ∧ ¬ m.preserves o source message recipient

end CWE
