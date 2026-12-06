import Vulnology.CWE.CWE1063StaticBlockConstruction
import Vulnology.CWE.ClassConstructionReport
import Vulnology.Theories.CheckedAssessment

namespace CWE.ClassConstruction.Source

inductive Rule where | construction | declarationInitializer

def Rule.meaning (rule : Rule) (e : Region) : Prop :=
  match rule with
  | .construction => CreationOfClassInstanceWithinStaticCodeBlock e.model ()
  | .declarationInitializer => e.hasDeclarationInitializer

def Rule.check (rule : Rule) (e : Region) : Bool :=
  e.kind == .staticBlock && match rule with
  | .construction => !e.creations.isEmpty
  | .declarationInitializer => e.creations.any (fun c => c.destination.isInitializer)

theorem Rule.correct (rule : Rule) (e : Region) : rule.check e = true ↔ rule.meaning e := by
  cases rule with
  | construction => simp [check, meaning, region_iff, List.isEmpty_iff]
  | declarationInitializer =>
    simp [check, meaning, Region.hasDeclarationInitializer, Destination.isInitializer_iff]

def assess (rule : Rule) (r file owner site digest approved) :=
  (inspect r file owner site digest approved).map rule.check

theorem positive_iff (rule : Rule) (r file owner site digest approved) :
    assess rule r file owner site digest approved = .ok true ↔
      ∃ e, inspect r file owner site digest approved = .ok e ∧ rule.meaning e :=
  CheckedAssessment.positive_iff _ _ _ rule.correct

theorem negative_iff (rule : Rule) (r file owner site digest approved) :
    assess rule r file owner site digest approved = .ok false ↔
      ∃ e, inspect r file owner site digest approved = .ok e ∧ ¬ rule.meaning e :=
  CheckedAssessment.negative_iff _ _ _ rule.correct

theorem error_iff (rule : Rule) (r file owner site digest approved reason) :
    assess rule r file owner site digest approved = .error reason ↔
      inspect r file owner site digest approved = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.ClassConstruction.Source
