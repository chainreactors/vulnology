import Vulnology.CWE.AuthenticationAlgorithmModel

/-! Actual authentication technique steps and an independently approved
assurance relation. Restoring a skipped step is evaluated in the SAME context
and input. A counterfactual result must establish strictly more assurance:
every justified assurance of the actual result survives, and at least one
additional assurance is established. Arbitrary omitted bookkeeping is not a
critical omission, and result inequality alone does not imply weakening. -/
namespace CWE

structure AuthenticationSteps (Context : Type u) (Input : Type v) (Output : Type w)
    (Step : Type x) (Assurance : Type y) where
  algorithm : AuthenticationAlgorithm Context Input Output
  techniqueUsed : Context → Prop
  requiredStep : Context → Step → Prop
  performed : Context → Input → Step → Prop
  restored : Context → Input → Step → Output
  establishes : Context → Input → Output → Assurance → Prop

variable {Context : Type u} {Input : Type v} {Output : Type w}
  {Step : Type x} {Assurance : Type y}

abbrev AuthenticationSteps.Weakened
    (m : AuthenticationSteps Context Input Output Step Assurance)
    (context : Context) (input : Input) (step : Step) : Prop :=
  (∀ assurance, m.establishes context input (m.algorithm.implementation context input) assurance →
    m.establishes context input (m.restored context input step) assurance) ∧
  ∃ assurance, m.establishes context input (m.restored context input step) assurance ∧
    ¬ m.establishes context input (m.algorithm.implementation context input) assurance

end CWE
