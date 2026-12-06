import Vulnology.Theories.Material
import Vulnology.CWE.ArchivedLayout
import Vulnology.CWE.PlatformLayoutReplay
import Vulnology.Theories.CheckedAssessment

namespace CWE.ArchivedLayout.Source

open PlatformLayout (Target)
open PlatformLayout.Source (Receipt validDigest)

inductive Role where | provider | client
  deriving DecidableEq, Lean.FromJson

structure Member where
  role : Role
  sha256 : String
  deriving Lean.FromJson

structure Library where
  name : String
  sha256 : String
  members : List Member
  deriving Lean.FromJson

structure Build where
  target : Target
  libraries : List Library
  deriving Lean.FromJson

structure Report where
  format : String
  archiver_sha256 : String
  layout : PlatformLayout.Source.Report
  builds : List Build
  deriving Lean.FromJson

/-- The host identifies the complete product modules as these archives and
binds that choice to the replay. Only the interface rule requires a policy. -/
structure Approval extends Receipt where
  owners : Owners
  boundary : Option Interface
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | invalidArchiveDigest | layout (error : PlatformLayout.Source.Error)
  | targetSet | emptyLibrary | repeatedLibrary | missingMember (role : Role) | repeatedMember (role : Role)
  | differentPlacement | differentBuilds | missingInterface
  deriving DecidableEq

def Build.owners (b : Build) : Except Error Owners := do
  let libs := b.libraries
  if libs.any (fun lib => lib.name.isEmpty || lib.members.isEmpty) then throw .emptyLibrary
  if !(libs.map (·.name)).Nodup then throw .repeatedLibrary
  if !libs.all (fun lib => validDigest lib.sha256 && lib.members.all (fun m => validDigest m.sha256)) then
    throw .invalidArchiveDigest
  let members := libs.flatMap fun lib => lib.members.map fun m => (m.role, lib.name)
  let owner := fun role => CheckedInput.lookupUnique (.missingMember role) (.repeatedMember role) role members
  return ⟨← owner .provider, ← owner .client⟩

private def policy : (q : Rule) → Option Interface → Except Error q.Policy
  | .placement, _ => pure ()
  | .interface, boundary => CheckedInput.require .missingInterface boundary

def inspect (q : Rule) (r : Report) (provider client pr cr rr : String) (approval : Option Approval) :
    Except Error (Evidence q) := do
  if r.format != "witness-c-archived-layout/1" then throw .wrongFormat
  if !validDigest r.archiver_sha256 then throw .invalidArchiveDigest
  let a ← CheckedInput.require (.layout .missingApproval) approval
  let s ← (PlatformLayout.Source.read r.layout provider client pr cr rr (some a.toReceipt)).mapError Error.layout
  let (build32, build64) ← CheckedInput.require .targetSet (Target.pair (·.target) r.builds)
  let o ← build32.owners
  if o != (← build64.owners) then throw .differentBuilds
  if o != a.owners then throw .differentPlacement
  return ⟨s, o, ← policy q a.boundary⟩

def assess (q r provider client pr cr rr a) := (inspect q r provider client pr cr rr a).map q.test

theorem positive_iff (q r provider client pr cr rr a) :
    assess q r provider client pr cr rr a = .ok true ↔
    ∃ e, inspect q r provider client pr cr rr a = .ok e ∧ q.meaning e :=
  CheckedAssessment.positive_iff _ _ _ q.correct

theorem negative_iff (q r provider client pr cr rr a) :
    assess q r provider client pr cr rr a = .ok false ↔
    ∃ e, inspect q r provider client pr cr rr a = .ok e ∧ ¬ q.meaning e :=
  CheckedAssessment.negative_iff _ _ _ q.correct

theorem error_iff (q r provider client pr cr rr a reason) :
    assess q r provider client pr cr rr a = .error reason ↔
    inspect q r provider client pr cr rr a = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.ArchivedLayout.Source
