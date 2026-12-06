import Vulnology.Theories.Material
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput

namespace CWE.CaptionReplay

structure Row where
  prompt : String
  tokens : List String
  weights : List Nat
  deriving Lean.FromJson, BEq

structure Procedure where
  prompts : List String
  seed : Nat
  sampler : String
  resetForEachSetting : Bool
  deriving Lean.FromJson

structure Draw where
  total : Nat
  ticket : Nat
  deriving Lean.FromJson

structure Run where
  topK : Nat
  captions : List String
  draws : List Draw
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  library : String
  libraryRevision : String
  trainingRevision : String
  modelRevision : String
  order : Nat
  rows : List Row
  procedure : Procedure
  procedureRevision : String
  runs : List Run
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  reportRevision : String
  interpreter : String
  libraryRevision : String
  trainingRevision : String
  modelRevision : String
  procedureRevision : String
  scope : String
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongInterpreter | wrongModel | wrongProcedure | unknownModelScope
  | unknownSetting | unobservedSetting | invalidTrace
  deriving DecidableEq

def revision (value approved : String) : Bool := SourceDigest.isSha256 value && value == approved

def checkModel (r : Report) (source sr rr : String) (a : Approval) : Except Error Unit := do
  if r.format != "witness-python-caption-inference/1" || source.isEmpty ||
      !revision sr a.sourceRevision || sr != r.source_sha256 then throw .wrongSource
  if !revision rr a.reportRevision then throw .wrongReport
  if !revision r.python_sha256 a.interpreter then throw .wrongInterpreter
  if a.scope != "compiled-gallery-caption" then throw .unknownModelScope
  let rows : List Row := [⟨"sky",["blue","gray"],[3,1]⟩,⟨"leaf",["green","gold"],[3,1]⟩]
  if r.library != "nltk.lm.MLE/3.9.2" || r.order != 2 || r.rows != rows ||
      !revision r.libraryRevision a.libraryRevision || !revision r.modelRevision a.modelRevision ||
      !revision r.trainingRevision a.trainingRevision then throw .wrongModel
  let prompts := (List.replicate 6 ["sky","leaf"]).flatten
  if !revision r.procedureRevision a.procedureRevision || r.procedure.prompts != prompts ||
      r.procedure.seed != 7 || r.procedure.sampler != "CPython.Random.randrange" ||
      !r.procedure.resetForEachSetting then throw .wrongProcedure
  return ()

def selectRun (r : Report) (topK : Option Nat) : Except Error (Run × Nat) := do
  if r.runs.map Run.topK != [1,2] then throw .invalidTrace
  let k ← CheckedInput.require .unknownSetting topK
  let run ← CheckedInput.lookupUnique .unobservedSetting .invalidTrace k (r.runs.map fun x => (x.topK,x))
  let (total, tickets) ← match k with
    | 1 => pure (3, [1,0,1,2,0,0,2,0,1,2,0,2])
    | 2 => pure (4, [2,1,3,0,0,0,2,0,1,0,0,3])
    | _ => throw .unobservedSetting
  if run.draws.map Draw.ticket != tickets || !run.draws.all (fun d => d.total == total && d.ticket < d.total) ||
      run.captions.length != r.procedure.prompts.length then throw .invalidTrace
  return (run,total)

structure Decoded where
  rows : List Row
  topK : Nat
  totalPerPrompt : Nat
  outputs : List (String × String)

def checkedOutputs (r : Report) (source sr rr : String) (a : Approval) (topK : Option Nat) : Except Error Decoded := do
  checkModel r source sr rr a
  let (run,total) ← selectRun r topK
  let outputs ← (r.procedure.prompts.zip (run.draws.zip run.captions)).mapM fun (prompt,(d,caption)) => do
    let row ← CheckedInput.lookupUnique .invalidTrace .invalidTrace prompt (r.rows.map fun x => (x.prompt,x))
    let token ← CheckedInput.require .invalidTrace row.tokens[if d.ticket < 3 then 0 else 1]?
    if caption != prompt ++ " " ++ token then throw .invalidTrace
    return (prompt,caption)
  return ⟨r.rows,run.topK,total,outputs⟩

end CWE.CaptionReplay
