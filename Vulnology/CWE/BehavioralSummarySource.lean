import Vulnology.Theories.Material
import Vulnology.CWE.CWE1117InsufficientBehavioralSummary
import Vulnology.CWE.CallableDocumentationSource
import Vulnology.Theories.CheckedInput

namespace CWE.BehavioralSummary.Source

abbrev File := CallableSource.File
abbrev Report := CallableSource.Report

structure RequirementInput where
  aspect : String
  subject : String
  acceptable : List String
  deriving Lean.FromJson

structure Policy where
  format : String
  language : String
  callable : String
  required : List RequirementInput
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (found : String)
  | wrongScope (language callable : String)
  | noRequirements
  | invalidRequirement (position : Nat)
  | invalidAnnotation (site : Nat)
  | documentation (error : CallableSource.Error)
  deriving DecidableEq

private def aspect (value : String) : Option Aspect :=
  match value with
  | "input" => some .input
  | "output" => some .output
  | "effect" => some .effect
  | "assumption" => some .assumption
  | "return-code" => some .returnCode
  | _ => none

def Policy.approved (policy : Policy) (file : File) : Except Error (Standard String) := do
  if policy.format != "witness-behavioral-summary-policy/1" then throw (.wrongFormat policy.format)
  if !CallableSource.supported file.language || policy.language != file.language || policy.callable != file.callable then
    throw (.wrongScope policy.language policy.callable)
  if policy.required.isEmpty then throw .noRequirements
  let rules ← (policy.required.zipIdx 1).foldlM (fun (prior : List Requirement) (row, index) => do
    let failure := Error.invalidRequirement index
    let category ← CheckedInput.require failure (aspect row.aspect)
    let detail : Detail := ⟨category, row.subject⟩
    if row.subject.isEmpty || row.acceptable.isEmpty || (row.acceptable.any (·.isEmpty)) ||
        prior.any (fun rule => rule.detail == detail) then throw failure
    return ⟨detail, .documentation, row.acceptable⟩ :: prior) []
  return ⟨policy.callable, rules.reverse⟩

private def claimsIn (comment : Conventions.CommentStyle.Comment) : Except Error Claims := do
  let mut claims := []
  for line in CallableSource.annotationLines comment do
    match CallableSource.annotationWords line with
    | tag :: kind :: subject :: (head :: tail) =>
        if tag == "@summary".toList then
          let chosen ← CheckedInput.require (.invalidAnnotation comment.site) (aspect (String.mk kind))
          claims := (⟨chosen, String.mk subject⟩, String.mk (List.intercalate [' '] (head :: tail))) :: claims
    | tag :: _ =>
        if tag == "@summary".toList then throw (.invalidAnnotation comment.site)
    | [] => pure ()
  return claims.reverse

def Report.observe (report : Report) (file : File) : Except Error (Summary String) := do
  let comments ← (CallableSource.Report.bind report file).mapError Error.documentation
  let claims ← comments.mapM claimsIn
  return ⟨file.callable, none, some claims.flatten⟩

def inspect (policy : Policy) (report : Report) (file : File) :
    Except Error (Standard String × Summary String) := do
  return (← policy.approved file, ← Report.observe report file)

def review (policy : Policy) (report : Report) (file : File) : Except Error (List Review) := do
  let (approved, observed) ← inspect policy report file
  return approved.required.map (·.review observed)

end CWE.BehavioralSummary.Source
