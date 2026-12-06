import Vulnology.Theories.Material
import Vulnology.CWE.SealedLabelEvidence
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.SealedLabel.Go

structure Trial where
  medium : Medium
  deliver : Bool
  keyBits : Nat
  label : String
  sealedBytes : Nat
  copiedBytes : Nat
  writes : Nat
  opened : String
  sameEnvelope : Bool
  received : Option String
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  go : String
  go_sha256 : String
  suite : String
  entry : String
  bindings : List String
  trials : List Trial
  deriving Lean.FromJson

structure Context where
  objective : String
  unit : String
  edition : String
  deriving DecidableEq, Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  keyBits : Nat
  medium : Medium
  deliver : Bool
  label : String
  sensitive : Option Bool
  classificationBasis : Option String
  context : Option Context
  minimum : Option Nat
  studyRevision : Option String
  deriving Lean.FromJson

structure Estimate where
  keyBits : Nat
  sound : Option Bool
  lower : Option Nat
  upper : Option Nat
  deriving Lean.FromJson

structure Study where
  reference : String
  assumptions : String
  suite : String
  context : Context
  estimates : List Estimate
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | unknownCompiler | wrongSource | wrongReport | wrongCallable | wrongSuite | differentBody
  | incompleteTrials | wrongDelivery (bits : Nat) (medium : Medium) (sent : Bool)
  | unobservedSelection | wrongLabel | unknownSensitivity | unknownContext | unreviewedStudy | wrongStudy
  | differentContext | unknownEstimate | duplicateEstimate | unknownSoundness | unknownMinimum
  | unknownLower | unknownUpper | reversedBounds | unresolvedStrength
  deriving DecidableEq

private def named (s : String) := !(s.toList.all Char.isWhitespace)

private def Report.body (r : Report) : Option String := do
  let [box,label,deliver,send,sealed] := r.bindings | none
  if !(r.entry :: r.bindings).Nodup || !(r.entry :: r.bindings).all (fun n => SourceByteSpan.identifier n 0 n) then none
  else return "package envelope\n\nimport \"crypto/cipher\"\n\nfunc " ++ r.entry ++ "(" ++ box ++ " cipher.AEAD, " ++
    label ++ " []byte, " ++ deliver ++ " bool, " ++ send ++ " func([]byte) error) ([]byte, error) {\n\t" ++
    sealed ++ " := " ++ box ++ ".Seal(nil, nil, " ++ label ++ ", nil)\n\tif " ++ deliver ++ " {\n\t\treturn " ++
    sealed ++ ", " ++ send ++ "(" ++ sealed ++ ")\n\t}\n\treturn " ++ sealed ++ ", nil\n}\n"

private def Trial.check (r : Trial) : Bool :=
  r.label == "blue" && r.opened == r.label && r.sealedBytes == r.label.utf8ByteSize + 28 &&
    if r.deliver then r.copiedBytes == r.sealedBytes && r.writes == 1 && r.sameEnvelope && r.received == some r.label
    else r.copiedBytes == 0 && r.writes == 0 && !r.sameEnvelope && r.received.isNone

private abbrev Trial.key (r : Trial) := (r.keyBits, r.medium, r.deliver)

def inspect (r : Report) (src sr rr : String) (a : Review) (revision : String) (study : Study) :
    Except Error Evidence := do
  if r.format != "witness-go-sealed-label/1" then throw .wrongFormat
  if !named r.go || !SourceDigest.isSha256 r.go_sha256 then throw .unknownCompiler
  if !SourceDigest.isSha256 sr || r.sourceRevision != sr || a.scope.revision != sr then throw .wrongSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .wrongReport
  if a.scope.language != "go" || a.scope.callable != r.entry then throw .wrongCallable
  if r.suite != "crypto/aes+cipher.NewGCMWithRandomNonce" then throw .wrongSuite
  if r.body != some src then throw .differentBody
  let expected := [128,256].flatMap fun bits => [Medium.storage,.transfer].flatMap fun m =>
    [false,true].map fun sent => (bits,m,sent)
  if r.trials.map Trial.key != expected then throw .incompleteTrials
  for t in r.trials do
    if !t.check then throw (.wrongDelivery t.keyBits t.medium t.deliver)
  let target ← CheckedInput.require .unobservedSelection (r.trials.find? (·.key == (a.keyBits,a.medium,a.deliver)))
  if target.label != a.label then throw .wrongLabel
  if !target.deliver then return .calculated
  let basis ← CheckedInput.require .unknownSensitivity a.classificationBasis
  if !named basis then throw .unknownSensitivity
  if !(← CheckedInput.require .unknownSensitivity a.sensitive) then return .ordinary
  let context ← CheckedInput.require .unknownContext a.context
  let approved ← CheckedInput.require .unreviewedStudy a.studyRevision
  if !SourceDigest.isSha256 revision || approved != revision || !named study.reference || !named study.assumptions then
    throw .wrongStudy
  if study.suite != r.suite then throw .wrongSuite
  if context != study.context || ![context.objective,context.unit,context.edition].all named then throw .differentContext
  let estimate ← CheckedInput.lookupUnique .unknownEstimate .duplicateEstimate target.keyBits
    (study.estimates.map fun v => (v.keyBits,v))
  if !(← CheckedInput.require .unknownSoundness estimate.sound) then return .unsound
  let minimum ← CheckedInput.require .unknownMinimum a.minimum
  let bound ← (NaturalThreshold.classify minimum estimate.lower estimate.upper).mapError fun
    | .reversed => .reversedBounds
    | .missingLower => .unknownLower
    | .missingUpper => .unknownUpper
    | .overlap => .unresolvedStrength
  return .assessed ⟨target.medium, minimum, bound⟩

def assess (r src sr rr a revision study) := (inspect r src sr rr a revision study).map Evidence.test

theorem positive_iff (r src sr rr a revision study) : assess r src sr rr a revision study = .ok true ↔
    ∃ e, inspect r src sr rr a revision study = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ Evidence.correct

theorem negative_iff (r src sr rr a revision study) : assess r src sr rr a revision study = .ok false ↔
    ∃ e, inspect r src sr rr a revision study = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ Evidence.correct

theorem error_iff (r src sr rr a revision study why) : assess r src sr rr a revision study = .error why ↔
    inspect r src sr rr a revision study = .error why := CheckedAssessment.error_iff _ _ _

end CWE.SealedLabel.Go
