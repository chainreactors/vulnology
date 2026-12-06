namespace CWE

/-- Actual input interpretations and independently intended meanings share the
same product, input and context. Several intended meanings may be acceptable;
ordinary differences between two acceptable meanings are not misinterpretation.
The meaning type can include explicit rejection and absent-field outcomes. -/
structure InputInterpretation (Context : Type u) (Product : Type v)
    (Input : Type w) (Meaning : Type x) where
  inScope : Context → Prop
  interprets : Context → Product → Input → Meaning → Prop
  intended : Context → Product → Input → Meaning → Prop
  securityDifference : Context → Product → Input → Meaning → Meaning → Prop

end CWE
