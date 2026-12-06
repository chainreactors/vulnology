import Vulnology.Theories.Material
import Vulnology.CWE.TlsSessionObservation
import Vulnology.CWE.CryptographicMethod
import Vulnology.Theories.SourceInspectionRule

namespace CWE.CryptographicMethod.TLS

open TLSExchange

inductive Party where | client | server
  deriving DecidableEq, BEq, Lean.FromJson

structure Basis where
  objective : String
  edition : String
  party : Party
  phase : Phase
  deriving DecidableEq, BEq, Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  plan : Plan
  basis : Option Basis
  criterionRevision : Option String
  deriving Lean.FromJson

structure Criterion where
  basis : Basis
  version : Version
  reference : String
  requiresProtectedCertificate : Option Bool
  remainingRequirementsCleared : Option Bool
  deriving Lean.FromJson

/-- Initial certificate-authenticated handshakes without resumption. RFC 5246
§§7.3, 7.4.2 and 7.4.6 place both certificates before ChangeCipherSpec.
RFC 8446 §§2 and 4.4.2 place both Certificate messages under handshake protection. -/
def protectedCertificate : Version → Bool | .tls12 => false | .tls13 => true

inductive Error where
  | observation (why : TLSExchange.Error) | unknownBasis | wrongBasis | unreviewedCriterion | missingReference
  | differentProtocol | unknownRequirement | incompleteAssessment
  deriving DecidableEq

def Criterion.classify (c : Criterion) (actual : Version) : Except Error Status := do
  if actual != c.version then throw .differentProtocol
  if c.reference.toList.all Char.isWhitespace then throw .missingReference
  let required ← CheckedInput.require .unknownRequirement c.requiresProtectedCertificate
  if required && !protectedCertificate actual then return .risky
  if c.remainingRequirementsCleared != some true then throw .incompleteAssessment
  return .acceptable

/-- A protocol number alone never establishes an adverse assessment. -/
theorem Criterion.risky_requires_certificate_protection (c : Criterion) (actual : Version)
    (found : c.classify actual = .ok .risky) : c.requiresProtectedCertificate = some true ∧ actual = .tls12 := by
  cases actual <;> cases needed : c.requiresProtectedCertificate with
  | none =>
    simp [classify, needed, CheckedInput.require, bind, Except.bind, pure, Except.pure] at found
    repeat' (split at found <;> try contradiction)
  | some b =>
    cases b <;> simp [classify, needed, protectedCertificate, CheckedInput.require, bind, Except.bind, pure, Except.pure] at found
    all_goals repeat' (split at found <;> try contradiction)
    all_goals cases found
    all_goals exact ⟨rfl,rfl⟩

structure Input where
  receipt : Report
  criterion : Criterion
  criterionRevision : String

structure Evidence where
  use : Use Empty Version Basis
  reviews : List (CryptographicMethod.Review Empty Version Basis)

def rule : SourceInspection.Rule Input Review Error Evidence where
  inspect input source sr rr review := do
    let outcome ← (input.receipt.observe source sr rr review.scope review.reportRevision review.plan).mapError Error.observation
    let basis ← CheckedInput.require .unknownBasis review.basis
    if [basis.objective,basis.edition].any (fun s => s.toList.all Char.isWhitespace) then throw .unknownBasis
    let some actual := outcome.atPhase basis.phase | return ⟨⟨none, [basis]⟩, []⟩
    let revision ← CheckedInput.require .unreviewedCriterion review.criterionRevision
    if !SourceDigest.isSha256 input.criterionRevision || revision != input.criterionRevision then throw .unreviewedCriterion
    let c := input.criterion
    if basis != c.basis then throw .wrongBasis
    let status ← c.classify actual
    return ⟨⟨some (.protocol actual), [basis]⟩, [⟨.protocol c.version, c.basis, status⟩]⟩
  meaning e := UseOfBrokenOrRiskyCryptographicAlgorithm e.use e.reviews
  decideMeaning _ := inferInstance

end CWE.CryptographicMethod.TLS
