namespace CWE

/-- The implementation is an edition of a concrete realization, distinct from its algorithm. -/
structure PrimitiveImplementation (Primitive Algorithm Implementation : Type) where
  primitive : Primitive
  algorithm : Algorithm
  implementation : Implementation
  deriving DecidableEq, BEq

inductive ImplementationConcern where
  | nonstandard | unproven | disallowed | noncompliant
  deriving DecidableEq, BEq

namespace PrimitiveImplementation

structure Use (P A I Standard : Type) where
  need : Option P
  selected : Option (PrimitiveImplementation P A I)
  applicable : List Standard

/-- A completed finding about this precise implementation under this standard edition. -/
structure Finding (P A I Standard : Type) where
  subject : PrimitiveImplementation P A I
  standard : Standard
  concern : ImplementationConcern

end PrimitiveImplementation

/-- CWE-1240. The product actually uses the assessed implementation of the algorithm to
meet this cryptographic primitive need under the standard to which the finding applies. -/
abbrev UseOfCryptographicPrimitiveWithRiskyImplementation
    (use : PrimitiveImplementation.Use P A I S) (findings : List (PrimitiveImplementation.Finding P A I S)) : Prop :=
  ∃ f ∈ findings, use.need = some f.subject.primitive ∧ use.selected = some f.subject ∧ f.standard ∈ use.applicable

instance [DecidableEq P] [DecidableEq A] [DecidableEq I] [DecidableEq S]
    (use : PrimitiveImplementation.Use P A I S) (findings : List (PrimitiveImplementation.Finding P A I S)) :
    Decidable (UseOfCryptographicPrimitiveWithRiskyImplementation use findings) := by
  unfold UseOfCryptographicPrimitiveWithRiskyImplementation
  infer_instance

end CWE
