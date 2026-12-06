import Vulnology.Theories.Material
import Vulnology.CWE.SourceCorrelation
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput

namespace CWE.SourceCorrelation.Publisher

structure Reading where
  Feed : String
  Batch : String
  Claim : String
  Value : String
  deriving Lean.FromJson, BEq

structure Outcome where
  SignatureValid : Bool
  PrimaryUsed : Bool
  Comparison : String
  Applied : Bool
  Disposition : String
  deriving Lean.FromJson, BEq

structure Trial where
  Mode : String
  Primary : Reading
  Peer : Option Reading
  Key : Nat
  Decision : Outcome
  deriving BEq

instance : Lean.FromJson Trial where
  fromJson? j := do
    let field := fun (k : String) => j.getObjVal? k
    return ⟨← Lean.fromJson? (← field "Mode"), ← Lean.fromJson? (← field "Primary"),
      ← Lean.fromJson? (← field "Peer"), ← Lean.fromJson? (← field "Key"), ← Lean.fromJson? (← field "Decision")⟩

structure Report where
  format : String
  sourceRevision : String
  entry : String
  bindings : List String
  vectorRevision : String
  goVersion : String
  go_sha256 : String
  trials : List Trial
  deriving Lean.FromJson

structure Occurrence where
  index : Nat
  mode : String
  batch : String
  claim : String
  primary : String
  peer : Option String
  deriving Lean.FromJson, BEq

structure Provenance where
  use : Occurrence
  primaryDomain : String
  peerDomain : String
  independent : Option Bool
  deriving Lean.FromJson

structure Policy where
  use : Occurrence
  correlationNeeded : Option Bool
  completeDecision : Option Bool
  alternativeDetection : Option Bool
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  vectorRevision : String
  goVersion : String
  go_sha256 : String
  selected : Nat
  policy : Option Policy
  provenance : Option Provenance
  deriving Lean.FromJson

inductive Error where
  | source | report | vectors | compiler | inventory | occurrence | noPolicy | differentDecision
  | unknownPurpose | unknownScope | partialDecision | unknownDetector | missingProvenance
  | conflictingProvenance | unknownIndependence | unrelatedProvenance
  deriving DecidableEq

private def primary : Reading := ⟨"desk","batch-3","edition","cg=="⟩
private def peer (feed value : String) := {primary with Feed := feed, Value := value}
private def plans : List (String × Option Reading × Nat) :=
  let good := peer "register" "cg=="
  let different := peer "register" "cw=="
  [("single",none,1),("single",some different,1),("observe",some different,1),("require",some good,1),
   ("require",some different,1),("require",some (peer "replica" "cg=="),1),("require",none,1),
   ("require",some {different with Batch := "batch-2"},1),("require",some {different with Claim := "format"},1),
   ("require",some good,0)]

private def expected (mode : String) (other : Option Reading) (key : Nat) : Outcome :=
  if key != 1 then ⟨false,false,"none",false,"signature rejected"⟩ else
    let comparison := if mode == "single" then "none" else match other with
      | none => "unavailable"
      | some q => if (q.Batch,q.Claim) != (primary.Batch,primary.Claim) then "different scope"
        else if q.Value == primary.Value then "agrees" else "differs"
    let applies := mode == "require"
    ⟨true,true,comparison,applies,if applies && comparison != "agrees" then "held" else "published"⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  if r.format != "witness-go-source-correlation/1" || sr != "01f69e6845b32cf37feb01312cc03bd03f35aca5a56b720215ff0892f993f46e" ||
      r.sourceRevision != sr || a.scope.revision != sr || a.scope.language != "go" || r.entry != "publish" ||
      a.scope.callable != r.entry || r.bindings != ["mode","primary","key","signature","peer"] ||
      !SourceByteSpan.identifier source 282 "publish" then throw .source
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .report
  if r.vectorRevision != "a4c5a2d685d0ac61a082c154c6254b2a44842bf0bf8866aaebb77ef98760bf27" ||
      a.vectorRevision != r.vectorRevision then throw .vectors
  if r.goVersion.isEmpty || !SourceDigest.isSha256 r.go_sha256 || (r.goVersion,r.go_sha256) != (a.goVersion,a.go_sha256) then throw .compiler
  if r.trials != plans.map (fun (m,p,k) => Trial.mk m primary p k (expected m p k)) then throw .inventory
  let t ← CheckedInput.require .occurrence r.trials[a.selected]?
  let use := Occurrence.mk a.selected t.Mode t.Primary.Batch t.Primary.Claim t.Primary.Feed (t.Peer.map Reading.Feed)
  let policy ← CheckedInput.require .noPolicy a.policy
  if policy.use != use then throw .differentDecision
  let needed ← CheckedInput.require .unknownPurpose policy.correlationNeeded
  let complete ← CheckedInput.require .unknownScope policy.completeDecision
  if !complete then throw .partialDecision
  let detector ← CheckedInput.require .unknownDetector policy.alternativeDetection
  let compared := ["agrees","differs"].contains t.Decision.Comparison
  let applied := compared && t.Decision.Applied
  let independence ← match a.provenance with
    | none => if applied then throw .missingProvenance else pure none
    | some p => do
      if !compared then throw .unrelatedProvenance
      if p.use != use then throw .differentDecision
      let separate ← CheckedInput.require .unknownIndependence p.independent
      if p.primaryDomain.isEmpty || p.peerDomain.isEmpty || (separate && p.primaryDomain == p.peerDomain) then
        throw .conflictingProvenance
      pure (some separate)
  -- A held decision due solely to an absent/out-of-scope corroborator does
  -- not publish on the authority of the primary value.
  let relied := t.Decision.PrimaryUsed && (t.Decision.Disposition == "published" || compared)
  return ⟨needed,complete,relied,false,compared,applied,independence,some detector,some t.Decision.SignatureValid,
    (if t.Decision.SignatureValid then some true else none),none⟩

def rule : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning a := MissingSourceCorrelation a.model ()
  decideMeaning _ := inferInstance

def verifiedWithoutCorrelation : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning a := a.signatureValid = some true ∧ a.unchangedSinceSigning = some true ∧ MissingSourceCorrelation a.model ()
  decideMeaning _ := inferInstance

end CWE.SourceCorrelation.Publisher
