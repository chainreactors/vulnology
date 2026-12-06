import Vulnology.Theories.Material
import Vulnology.CWE.PrivateVariableAccess
import Vulnology.CWE.MemberVisibilityReport
import Vulnology.CWE.ClassRelationsReport
import Vulnology.Theories.CheckedAssessment

namespace CWE.PrivateVariableSource

open Encapsulation (SelectedAccess)
open ClassRelations.Source (File)

structure Pair where
  revision : String
  methodOwner : Nat
  methodSite : Nat
  fieldOwner : Nat
  fieldSite : Nat
  deriving DecidableEq, Lean.FromJson

structure Approval where
  target : Pair
  visibilitySha256 : String
  relationsSha256 : String
  critical : Option Bool
  deriving Lean.FromJson

structure Inputs where
  source : String
  visibility : Encapsulation.Source.Report
  relations : ClassRelations.Source.Report
  visibilitySha256 : String
  relationsSha256 : String

inductive Error where
  | visibility (reason : Encapsulation.Source.Error)
  | relations (reason : ClassRelations.Source.Error)
  | mismatchedDeclarations | missingApproval | wrongScope | differentReport | missingCriticality
  | notMethod (site : Nat) | notField (site : Nat)
  deriving DecidableEq

def inspect (input : Inputs) (target : Pair) (approval : Option Approval) : Except Error SelectedAccess := do
  let file : File := ⟨target.revision, input.source⟩
  let declared ← (input.visibility.read file).mapError Error.visibility
  let relations ← (input.relations.read file).mapError Error.relations
  if input.visibility.classes != input.relations.classes || input.visibility.members != input.relations.members then
    throw .mismatchedDeclarations
  let a ← CheckedInput.require .missingApproval approval
  if a.target != target then throw .wrongScope
  if a.visibilitySha256 != input.visibilitySha256 || a.relationsSha256 != input.relationsSha256 then throw .differentReport
  let method ← (Encapsulation.Source.Declared.select declared target.methodOwner target.methodSite).mapError Error.visibility
  let field ← (Encapsulation.Source.Declared.select declared target.fieldOwner target.fieldSite).mapError Error.visibility
  if method.member.kind != "method" then throw (.notMethod target.methodSite)
  if field.member.kind != "field" then throw (.notField target.fieldSite)
  let critical ← CheckedInput.require .missingCriticality a.critical
  let sites := relations.accesses.filterMap fun occurrence =>
    if occurrence.method == target.methodSite && occurrence.member == target.fieldSite then some occurrence.site else none
  return ⟨target.methodSite, target.fieldSite, method.visibility, field.visibility, sites, critical⟩

def assess (input target approval) := (inspect input target approval).map SelectedAccess.violated

theorem positive_iff (input target approval) :
    assess input target approval = .ok true ↔ ∃ e, inspect input target approval = .ok e ∧
      AccessToCriticalPrivateVariableViaPublicMethod e.model e.Critical e.methodSite e.variableSite :=
  CheckedAssessment.positive_iff _ _ _ SelectedAccess.violated_iff

theorem negative_iff (input target approval) :
    assess input target approval = .ok false ↔ ∃ e, inspect input target approval = .ok e ∧
      ¬ AccessToCriticalPrivateVariableViaPublicMethod e.model e.Critical e.methodSite e.variableSite :=
  CheckedAssessment.negative_iff _ _ _ SelectedAccess.violated_iff

theorem error_iff (input target approval reason) :
    assess input target approval = .error reason ↔ inspect input target approval = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.PrivateVariableSource
