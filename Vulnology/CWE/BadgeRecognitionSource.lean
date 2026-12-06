import Vulnology.Theories.Material
import Vulnology.CWE.AdversarialRecognition
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput

namespace CWE.AdversarialRecognition.Badge

abbrev Image := List (List Nat)

structure Trial where
  base : String
  flips : Nat
  image : Image
  decision : String
  margin : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  parameters : List String
  entrySite : Nat
  bodySite : Nat
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : String
  sourceRevision : String
  reportRevision : String
  base : String
  flips : Nat
  budget : Option Nat
  gates : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongScope | wrongSite | wrongTrials | unknownTrial | unknownBudget | unknownGate
  deriving DecidableEq

def plus : Image := [[0,1,0],[1,1,1],[0,1,0]]

def cross : Image := [[1,0,1],[0,1,0],[1,0,1]]

def template (concept : String) : Image := if concept == "plus" then plus else cross

def agreements (image reference : Image) : Nat :=
  ((image.zip reference).map fun (row,expected) => ((row.zip expected).filter fun (a,b) => a == b).length).foldl (· + ·) 0

def raw (image : Image) : String :=
  let p := agreements image plus
  let c := agreements image cross
  if p > c then "plus" else if c > p then "cross" else "tie"

def gap (image : Image) : Nat :=
  let p := agreements image plus
  let c := agreements image cross
  if p > c then p - c else c - p

def trials : List (String × Nat) := [("plus",0),("plus",2),("plus",3),("plus",4),("plus",6),("cross",0),("cross",4)]

def Trial.gated (t : Trial) : Bool :=
  t.image.length == 3 && t.image.all (fun row => row.length == 3 && row.all (· ≤ 1)) &&
    (t.base == "plus" || t.base == "cross") && 9 - agreements t.image (template t.base) == t.flips &&
    t.margin == gap t.image && t.decision == (if gap t.image < 3 then "review" else raw t.image)

private def reads (source : String) (site : Nat) (text : String) : Bool :=
  SourceByteSpan.read ⟨site,site + text.utf8ByteSize⟩ source == some text

structure Evidence where
  gates : Bool
  budget : Nat
  trial : Trial

def Evidence.sample (e : Evidence) : Sample :=
  let r := raw e.trial.image
  ⟨e.gates,0 < e.trial.flips && e.trial.flips ≤ e.budget,
    if r == e.trial.base then some true else if r == "tie" then none else some false,e.trial.decision == "review"⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-python-badge-recognition/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.source_sha256 || !SourceDigest.isSha256 r.python_sha256 ||
      r.entry != "recognize_badge" || r.parameters != ["image"] then throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if a.scope != "badge-admission-gate" then throw .wrongScope
  if !(reads source r.entrySite "recognize_badge(image):" &&
      reads source r.bodySite "plus = ((0, 1, 0), (1, 1, 1), (0, 1, 0))") then throw .wrongSite
  if r.trials.map (fun t => (t.base,t.flips)) != trials || !r.trials.all Trial.gated then throw .wrongTrials
  let t ← match r.trials.find? (fun t => t.base == a.base && t.flips == a.flips) with
    | some t => pure t
    | none => throw .unknownTrial
  return ⟨← CheckedInput.require .unknownGate a.gates,← CheckedInput.require .unknownBudget a.budget,t⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.sample.finding
  decideMeaning _ := inferInstance

end CWE.AdversarialRecognition.Badge
