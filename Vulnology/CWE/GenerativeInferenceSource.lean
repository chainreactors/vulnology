import Vulnology.Theories.Material
import Vulnology.CWE.GenerativeInferenceSettings
import Vulnology.CWE.CaptionReplay
import Vulnology.Theories.SourceInspectionRule

namespace CWE.InferenceSettings.Caption

structure Reference where
  prompt : String
  caption : String
  deriving Lean.FromJson

structure Review extends CaptionReplay.Approval where
  topK : Option Nat
  metric : String
  references : Option (List Reference)
  basis : String
  weightLaw : Option String
  reliance : Option Bool
  allowedErrors : Option Nat
  per : Option Nat
  deriving Lean.FromJson

inductive Error where
  | producer (reason : CaptionReplay.Error)
  | unknownMetric | unknownLabels | differentLabels
  | unknownPopulation | unknownDistribution | unknownReliance | unknownLimit | invalidLimit
  deriving DecidableEq

def measure (trace : CaptionReplay.Decoded) (a : Review) : Except Error (Nat × Nat) := do
  if a.metric != "exact-caption-error" then throw .unknownMetric
  let refs ← CheckedInput.require .unknownLabels a.references
  if refs.map Reference.prompt != trace.rows.map CaptionReplay.Row.prompt || refs.any (fun ref => ref.caption.isEmpty) then throw .differentLabels
  let mut errors := 0
  for (prompt,caption) in trace.outputs do
    let reference ← CheckedInput.lookupUnique .differentLabels .differentLabels prompt (refs.map fun x => (x.prompt,x.caption))
    if caption != reference then errors := errors + 1
  match a.basis with
    | "observed-suite" => pure (errors, trace.outputs.length)
    | "finite-law" => do
      if a.weightLaw != some "uniform-prompts-uniform-retained-tickets" then throw .unknownDistribution
      let mut bad := 0
      for (row, ref) in trace.rows.zip refs do
        for (token,weight) in (row.tokens.zip row.weights).take trace.topK do
          if row.prompt ++ " " ++ token != ref.caption then bad := bad + weight
      pure (bad, trace.rows.length * trace.totalPerPrompt)
    | _ => throw .unknownPopulation

def resolve (r : CaptionReplay.Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  let trace ← (CaptionReplay.checkedOutputs r source sr rr a.toApproval a.topK).mapError Error.producer
  let (count,size) ← measure trace a
  let relies ← CheckedInput.require .unknownReliance a.reliance
  let allowed ← CheckedInput.require .unknownLimit a.allowedErrors
  let per ← CheckedInput.require .unknownLimit a.per
  if per == 0 || allowed > per then throw .invalidLimit
  return ⟨relies,count,size,allowed,per⟩

def rule : SourceInspection.Rule CaptionReplay.Report Review Error Assessment where
  inspect := resolve
  meaning a := InsecureGenerativeInferenceSettings a.evaluation
  decideMeaning a := decidable_of_iff _ a.checked.symm

end CWE.InferenceSettings.Caption
