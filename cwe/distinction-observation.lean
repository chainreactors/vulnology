namespace CWE

/-- One decision and a comparison on the same input and actual state. Only the
indicated distinction changes in the comparison; both effects denote observed
operations or their outcomes. -/
structure DistinctionObservation (Class Effect : Type) where
  actual : Class
  assumed : Option Class
  effect : Effect
  correctedEffect : Effect

end CWE
