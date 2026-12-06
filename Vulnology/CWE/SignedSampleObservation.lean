import Vulnology.Theories.Material
import Vulnology.Theories.Ed25519VerifySource
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedAssessment

namespace CWE.SignedSamples

structure Vector where
  publicKey : String
  message : String
  signature : String
  deriving Lean.FromJson, BEq

structure Intake where
  «package» : String
  entry : String
  rows : String
  label : String
  verified : String
  ready : String
  deriving Lean.FromJson

private def Intake.binds (g : Intake) (source : String) : Bool :=
  let params := [g.rows, g.label, g.verified, g.ready]
  params.Nodup && (g.package :: g.entry :: params).all (fun n => SourceByteSpan.identifier n 0 n) &&
    source == "package " ++ g.package ++ "\n\nfunc " ++ g.entry ++ "(" ++ g.rows ++ " []string, " ++
      g.label ++ " string, " ++ g.verified ++ ", " ++ g.ready ++ " bool) []string {\n\tif " ++ g.verified ++
      " && " ++ g.ready ++ " {\n\t\treturn append(" ++ g.rows ++ ", " ++ g.label ++ ")\n\t}\n\treturn " ++ g.rows ++ "\n}\n"

structure Disposition where
  verified : Bool
  rows : List String
  deriving Lean.FromJson, BEq

structure Trial where
  sample : Nat
  ready : Bool
  actual : Disposition
  reference : List Disposition
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  intakeRevision : String
  vectorRevision : String
  go_sha256 : String
  go : String
  intake : Intake
  vectors : List Vector
  trials : List Trial
  deriving Lean.FromJson

structure Materials where
  source : String
  intake : String
  vectors : List Vector
  parsed : Ed25519VerifySource.Report
  report : Report

structure Revisions where
  source : String
  intake : String
  vectors : String
  parser : String
  report : String

structure Review (Policy : Type) where
  scope : SourcePolicy.Scope
  intakeRevision : String
  vectorRevision : String
  parserRevision : String
  reportRevision : String
  sample : Nat
  ready : Bool
  expectedKey : Option String
  policy : Policy
  deriving Lean.FromJson

inductive Error where
  | source (why : SourceOperands.Error) | wrongFormat | missingCompiler | differentSource
  | differentIntake | differentVectors | differentParser | differentReport | wrongParameters | wrongOperands
  | invalidSamples | incompleteTrials | wrongTrial | inconsistentResults | unknownKey | unknownPurpose | unknownValidity | unknownCriterion
  deriving DecidableEq

structure Observation where
  usedKey : Nat
  requiredKey : Nat
  actual : Disposition
  reference : Disposition

private def hexadecimal (s : String) : Bool :=
  s.length % 2 == 0 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def Vector.valid (v : Vector) : Bool :=
  v.publicKey.length == 64 && v.signature.length == 128 && [v.publicKey,v.signature,v.message].all hexadecimal

private def expected (sample : Nat) (ready verified : Bool) : Disposition :=
  ⟨verified, if ready && verified then ["sample-" ++ toString sample] else []⟩

def observe (m : Materials) (v : Revisions) (a : Review P) : Except Error Observation := do
  let r := m.report
  if r.format != "witness-go-signed-samples/1" then throw .wrongFormat
  if r.go.isEmpty || !SourceDigest.isSha256 r.go_sha256 then throw .missingCompiler
  if !SourceDigest.isSha256 v.source || r.sourceRevision != v.source || a.scope.revision != v.source then throw .differentSource
  if !SourceDigest.isSha256 v.parser || a.parserRevision != v.parser then throw .differentParser
  if !SourceDigest.isSha256 v.report || a.reportRevision != v.report then throw .differentReport
  if !SourceDigest.isSha256 v.intake || r.intakeRevision != v.intake || a.intakeRevision != v.intake ||
      !r.intake.binds m.intake then throw .differentIntake
  if !SourceDigest.isSha256 v.vectors || r.vectorRevision != v.vectors || a.vectorRevision != v.vectors ||
      r.vectors != m.vectors then throw .differentVectors
  let args ← (m.parsed.bindings a.scope m.source).mapError Error.source
  let params := m.parsed.caller.parameters
  let [first, second] := params.filter (·.type == "crypto/ed25519.PublicKey") | throw .wrongParameters
  let [message, proof] := params.filter (·.type == "[]byte") | throw .wrongParameters
  if params.length != 4 || args.message != message.site || args.signature != proof.site ||
      ![first.site, second.site].contains args.key then throw .wrongOperands
  let [one,two] := m.vectors | throw .invalidSamples
  if !one.valid || !two.valid || one.publicKey == two.publicKey then throw .invalidSamples
  let key ← CheckedInput.require .unknownKey a.expectedKey
  let keySite ← if key == one.publicKey then pure first.site else if key == two.publicKey then pure second.site else throw .unknownKey
  let grid := [(1,false), (1,true), (2,false), (2,true)]
  if r.trials.map (fun row => (row.sample,row.ready)) != grid then throw .incompleteTrials
  let rows ← r.trials.mapM fun row => do
    let [a₁,a₂] := row.reference | throw .incompleteTrials
    if a₁ != expected row.sample row.ready (row.sample == 1) ||
        a₂ != expected row.sample row.ready (row.sample == 2) ||
        row.actual != (if args.key == first.site then a₁ else a₂) then throw .inconsistentResults
    return ((row.sample,row.ready), (row.actual, if keySite == first.site then a₁ else a₂))
  let (actual, reference) ← CheckedInput.require .wrongTrial (rows.lookup (a.sample,a.ready))
  return ⟨args.key, keySite, actual, reference⟩

structure Rule (Policy Evidence : Type) where
  interpret : Observation → Policy → Except Error Evidence
  meaning : Evidence → Prop
  decideMeaning : DecidablePred meaning

def Rule.inspect (rule : Rule P E) (m : Materials) (v : Revisions) (a : Review P) : Except Error E := do
  let o ← observe m v a
  rule.interpret o a.policy

def Rule.assess (rule : Rule P E) (m v a) :=
  (rule.inspect m v a).map (fun e => @decide _ (rule.decideMeaning e))

theorem Rule.positive_iff (rule : Rule P E) (m v a) : rule.assess m v a = .ok true ↔
    ∃ e, rule.inspect m v a = .ok e ∧ rule.meaning e := by
  letI := rule.decideMeaning
  exact CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem Rule.negative_iff (rule : Rule P E) (m v a) : rule.assess m v a = .ok false ↔
    ∃ e, rule.inspect m v a = .ok e ∧ ¬ rule.meaning e := by
  letI := rule.decideMeaning
  exact CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem Rule.error_iff (rule : Rule P E) (m v a why) : rule.assess m v a = .error why ↔
    rule.inspect m v a = .error why := CheckedAssessment.error_iff _ _ _

end CWE.SignedSamples
