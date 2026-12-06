namespace CWE

/-- A product uses a mechanism that automatically transforms code. Possible
effects are bound to that mechanism and deployment; security assumptions are
independent of both the transformation and its output. An observed effect is
one way to establish capability, but an actual exploit is not required. -/
structure AutomatedOptimization (Context : Type u) (Mechanism : Type v)
    (Effect : Type w) (Assumption : Type x) where
  uses : Context → Mechanism → Prop
  optimizesCodeAutomatically : Mechanism → Prop
  canProduce : Context → Mechanism → Effect → Prop
  unintended : Context → Mechanism → Effect → Prop
  intendedSecurityAssumption : Context → Assumption → Prop
  mayViolate : Context → Effect → Assumption → Prop

end CWE
