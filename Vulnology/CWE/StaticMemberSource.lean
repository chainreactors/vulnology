import Vulnology.Theories.Material
import Vulnology.CWE.CWE1042StaticMemberOutsideSingleton
import Vulnology.CWE.MemberVisibilityReport
import Vulnology.CWE.ClassConstructionReport
import Vulnology.Theories.CheckedAssessment

namespace CWE.StaticMemberSource

open ClassRelations.Source (File)
open SingletonClass (Evidence)

structure Inputs where
  file : File
  visibility : Encapsulation.Source.Report
  construction : ClassConstruction.Source.Report
  visibilityDigest : String
  constructionDigest : String

structure Target where
  owner : Nat
  memberSite : Nat
  regionOwner : Nat
  regionSite : Nat

structure Approval where
  visibility : String
  construction : String
  deriving Lean.FromJson

inductive Failure where
  | missingApproval | differentVisibility | mismatchedClasses
  | visibility (reason : Encapsulation.Source.Error)
  | construction (reason : ClassConstruction.Source.Failure)
  | notField (site : Nat) | insufficientCreationEvidence (owner : Nat)
  deriving DecidableEq

def inspect (i : Inputs) (t : Target) (approval : Option Approval) : Except Failure Evidence := do
  let a ← CheckedInput.require .missingApproval approval
  if i.visibilityDigest != a.visibility then throw .differentVisibility
  let declared ← (i.visibility.read i.file).mapError Failure.visibility
  let d ← (Encapsulation.Source.Declared.select declared t.owner t.memberSite).mapError Failure.visibility
  let field ← CheckedInput.require (.notField t.memberSite) d.field?
  if i.visibility.classes != i.construction.classes then throw .mismatchedClasses
  let region ← (ClassConstruction.Source.inspect i.construction i.file t.regionOwner t.regionSite
    i.constructionDigest (some a.construction)).mapError Failure.construction
  let sites := region.creations.filterMap fun c => if c.target == field.owner then some c.site else none
  if sufficient : field.mutableStatic = true → SingletonClass.twoSites sites = true then
    return ⟨field, sites, fun mutableField => SingletonClass.twoSites_sound (sufficient mutableField)⟩
  else throw (.insufficientCreationEvidence field.owner)

def assess (i t approval) := (inspect i t approval).map (fun e => e.field.mutableStatic)

theorem positive_iff (i t a) : assess i t a = .ok true ↔
    ∃ e, inspect i t a = .ok e ∧ e.meaning := CheckedAssessment.positive_iff _ _ _ Evidence.correct

theorem negative_iff (i t a) : assess i t a = .ok false ↔
    ∃ e, inspect i t a = .ok e ∧ ¬ e.meaning := CheckedAssessment.negative_iff _ _ _ Evidence.correct

theorem error_iff (i t a reason) : assess i t a = .error reason ↔
    inspect i t a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.StaticMemberSource
