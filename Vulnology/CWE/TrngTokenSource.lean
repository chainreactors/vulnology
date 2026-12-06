import Vulnology.Theories.Material
import Vulnology.CWE.TrngExhaustion
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput

namespace CWE.TRNGExhaustion.Token

structure Trial where
  source : String
  supply : Nat
  token : String
  error : String
  deriving Lean.FromJson

structure Sites where
  drawToken : Nat
  ReadFull : Nat
  EncodeToString : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  entry : String
  bindings : List String
  go_sha256 : String
  goVersion : String
  trials : List Trial
  sites : Sites
  deriving Lean.FromJson

structure Review where
  scope : String
  sourceRevision : String
  reportRevision : String
  runtimeRevision : String
  source : String
  trueRandom : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongRuntime | wrongScope | wrongSite | wrongTrials | unknownSource | unknownGenerator
  deriving DecidableEq

def required : Nat := 16

def supplies : List (String × Nat) := [("complete",16),("short",8),("empty",0),("failing",0)]

def Trial.handled (t : Trial) : Bool :=
  if t.supply == required then t.token == "000102030405060708090a0b0c0d0e0f" && t.error.isEmpty
  else t.token.isEmpty && t.error == "entropy unavailable"

private def reads (source : String) (site : Nat) (text : String) : Bool :=
  SourceByteSpan.read ⟨site,site + text.utf8ByteSize⟩ source == some text

structure Evidence where
  trueRandom : Bool
  trial : Trial

def Evidence.sample (e : Evidence) : Sample :=
  ⟨e.trueRandom,e.trial.supply < required,if e.trial.token.isEmpty then none else some (4 * e.trial.token.length)⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-go-trng-token/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.sourceRevision || r.entry != "drawToken" || r.bindings != ["source"] then
    throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if !SourceDigest.isSha256 r.go_sha256 || r.go_sha256 != a.runtimeRevision || r.goVersion.isEmpty then
    throw .wrongRuntime
  if a.scope != "nonblocking-entropy-source" then throw .wrongScope
  let s := r.sites
  if !(reads source s.drawToken "drawToken(source io.Reader) (string, error)" &&
      reads source s.ReadFull "ReadFull(source, buffer); err != nil" &&
      reads source s.EncodeToString "EncodeToString(buffer), nil" &&
      s.drawToken < s.ReadFull && s.ReadFull < s.EncodeToString) then throw .wrongSite
  if r.trials.map (fun t => (t.source,t.supply)) != supplies || !r.trials.all Trial.handled then throw .wrongTrials
  let t ← match r.trials.find? (·.source == a.source) with
    | some t => pure t
    | none => throw .unknownSource
  return ⟨← CheckedInput.require .unknownGenerator a.trueRandom,t⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.sample.finding
  decideMeaning _ := inferInstance

end CWE.TRNGExhaustion.Token
