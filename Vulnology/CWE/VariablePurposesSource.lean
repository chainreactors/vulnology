import Vulnology.Theories.Material
import Vulnology.CWE.VariablePurposesEvidence
import Vulnology.Theories.BindingUsesSource
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.VariablePurposes.Source

open SourceBindingUses (Kind Target Report)

/-- Separate records allow the read and write of a single increment token to
carry different semantic identities. A known empty list is explicit evidence. -/
structure Attribution where
  site : Nat
  kind : Kind
  identities : Option (List String)
  deriving Lean.FromJson

abbrev Attribution.key (a : Attribution) := (a.site, a.kind)

structure Approval where
  reportSha256 : String
  target : Target
  attributions : List Attribution
  deriving Lean.FromJson

inductive Gap where
  | missingUse (site : Nat) (kind : Kind) | unknownIdentities (site : Nat) (kind : Kind)
  deriving DecidableEq

inductive Failure where
  | report (reason : SourceBindingUses.Error) | missingApproval | differentReport | wrongTarget
  | foreignUse (site : Nat) (kind : Kind)
  | insufficient (gaps : List Gap) | ambiguousUse (site : Nat) (kind : Kind)
  | emptyIdentity (site : Nat) (kind : Kind)
  deriving DecidableEq

abbrev Evidence := Assessment String Nat String String Gap

def inspect (r : Report) (scope : SourcePolicy.Scope) (source digest : String) (t : Target)
    (approval : Option Approval) : Except Failure Evidence := do
  let a ← CheckedInput.require .missingApproval approval
  if a.reportSha256 != digest then throw .differentReport
  if a.target != t then throw .wrongTarget
  let uses ← (r.select scope source t).mapError Failure.report
  let keys := uses.map SourceBindingUses.Use.key
  let mut entries : List ((Nat × Kind) × Option (List String)) := []
  for entry in a.attributions do
    if !keys.contains entry.key then throw (.foreignUse entry.site entry.kind)
    if (entries.lookup entry.key).isSome then throw (.ambiguousUse entry.site entry.kind)
    entries := (entry.key, entry.identities) :: entries
  let mut tasks := []
  let mut instances := []
  let mut missing := []
  for use in uses do
    match entries.lookup use.key with
    | none => missing := .missingUse use.site use.kind :: missing
    | some none => missing := .unknownIdentities use.site use.kind :: missing
    | some (some ids) =>
      if ids.any String.isEmpty then throw (.emptyIdentity use.site use.kind)
      match use.kind with
      | .condition | .read => tasks := ids ++ tasks
      | .write => instances := ids ++ instances
  let known : Inventory String Nat String String := ⟨scope.callable, t.binding, tasks, instances⟩
  let gaps := missing.reverse
  if sufficient : gaps = [] ∨ known.check = true then return ⟨known, gaps, sufficient⟩
  else throw (.insufficient gaps)

def assess (r scope source digest t approval) := (inspect r scope source digest t approval).map (fun e => e.known.check)

theorem positive_iff (r scope source digest t approval) :
    assess r scope source digest t approval = .ok true ↔
      ∃ e, inspect r scope source digest t approval = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ Assessment.correct

theorem negative_iff (r scope source digest t approval) :
    assess r scope source digest t approval = .ok false ↔
      ∃ e, inspect r scope source digest t approval = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ Assessment.correct

theorem error_iff (r scope source digest t approval reason) :
    assess r scope source digest t approval = .error reason ↔ inspect r scope source digest t approval = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.VariablePurposes.Source
