import Vulnology.Theories.Material
import Vulnology.CWE.CryptographicMethod
import Vulnology.Theories.PythonHashlibDigest
import Vulnology.Theories.SourceInspectionRule

namespace CWE.CryptographicMethod.Source

open PythonSource.FunctionReceipt PythonSource.HashlibDigest

/-- A returned prefix is part of the selected method's identity. -/
structure DigestMethod where
  algorithm : Algorithm
  hexChars : Nat
  deriving Lean.FromJson, DecidableEq, BEq

structure Basis where
  objective : String
  edition : String
  deriving Lean.FromJson, DecidableEq, BEq

structure Criterion where
  reference : String
  subject : DigestMethod
  basis : Basis
  minimumOutputBits : Nat
  securityRequirement : Option Bool
  remainingRequirementsCleared : Option Bool
  deriving Lean.FromJson

structure Review extends Approval where
  applicable : Option Basis
  criterionRevision : Option String
  deriving Lean.FromJson

structure Input where
  receipt : Report
  criterion : Criterion
  criterionRevision : String

inductive Error where
  | observation (why : PythonSource.HashlibDigest.Error) | unknownBasis | wrongBasis | unreviewedCriterion
  | invalidCriterion | otherMethod | unknownRequirement | incompleteAssessment
  deriving DecidableEq

/-- Each hexadecimal digit carries at most four bits of output space. A necessary
domain-size requirement gives an upper-bound rejection. Sufficient width alone
cannot clear the remaining security requirements of this configured method. -/
def Criterion.classify (c : Criterion) (observed : DigestMethod) : Except Error Status := do
  if c.subject != observed then throw .otherMethod
  if c.reference.toList.all Char.isWhitespace || c.minimumOutputBits = 0 then throw .invalidCriterion
  let required ← CheckedInput.require .unknownRequirement c.securityRequirement
  if required && 4 * observed.hexChars < c.minimumOutputBits then return .risky
  if c.remainingRequirementsCleared != some true then throw .incompleteAssessment
  return .acceptable

structure Evidence where
  use : Use DigestMethod Empty Basis
  reviews : List (CryptographicMethod.Review DigestMethod Empty Basis)

def rule : SourceInspection.Rule Input Review Error Evidence where
  inspect input source sr rr review := do
    let width ← (input.receipt.observe source sr rr review.toApproval).mapError Error.observation
    let basis ← CheckedInput.require .unknownBasis review.applicable
    if [basis.objective, basis.edition].any (fun s => s.toList.all Char.isWhitespace) then throw .unknownBasis
    let pinned ← CheckedInput.require .unreviewedCriterion review.criterionRevision
    if !SourceDigest.isSha256 input.criterionRevision || pinned != input.criterionRevision then throw .unreviewedCriterion
    let c := input.criterion
    if c.basis != basis then throw .wrongBasis
    let method : DigestMethod := ⟨input.receipt.algorithm, width⟩
    let status ← c.classify method
    return ⟨⟨some (.algorithm method), [basis]⟩, [⟨.algorithm c.subject, c.basis, status⟩]⟩
  meaning e := UseOfBrokenOrRiskyCryptographicAlgorithm e.use e.reviews
  decideMeaning _ := inferInstance

end CWE.CryptographicMethod.Source
