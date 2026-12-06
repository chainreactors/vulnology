import Vulnology.Theories.Material
import Vulnology.CWE.CWE1126VariableScope
import Vulnology.Theories.BindingUsesSource
import Vulnology.Theories.CheckedAssessment

namespace CWE.VariableScope.Source

open SourceBindingUses (Target)

structure Report extends SourceBindingUses.Report where
  scopes : List SourceByteSpan
  deriving Lean.FromJson

inductive Failure where
  | uses (reason : SourceBindingUses.Error) | wrongFormat | missingRoot
  | invalidScope (span : SourceByteSpan) | notLocalDeclaration | outsideScope (site : Nat)
  deriving DecidableEq

abbrev Evidence := VariableScope SourceByteSpan Nat
abbrev meaning (e : Evidence) :=
  DeclarationOfVariableWithUnnecessarilyWideScope e SourceByteSpan.containsSpan SourceByteSpan.containsSite

private def scopeSpelling (language source : String) (span : SourceByteSpan) : Bool :=
  span.start_byte < span.end_byte && (span.read source).isSome &&
    (SourceByteSpan.mk (span.end_byte - 1) span.end_byte).read source == some "}" &&
    ((SourceByteSpan.mk span.start_byte (span.start_byte + 1)).read source == some "{" ||
     (language == "go" && ["if", "for"].any (SourceByteSpan.identifier source span.start_byte)))

def inspect (r : Report) (scope : SourcePolicy.Scope) (source : String) (t : Target) : Except Failure Evidence := do
  if r.format != "witness-binding-scopes-source/1" then throw .wrongFormat
  let accesses ← (r.toReport.selectInventory scope source t).mapError Failure.uses
  let root := SourceByteSpan.mk (r.start_byte - 1) (r.end_byte + 1)
  let first :: rest := r.scopes | throw .missingRoot
  if first != root then throw .missingRoot
  if !root.containsSite t.binding then throw .notLocalDeclaration
  let mut declared := root
  let mut prior := root.start_byte
  let mut ancestors := [root]
  for region in rest do
    ancestors := ancestors.dropWhile (fun parent => parent.end_byte ≤ region.start_byte)
    if prior ≥ region.start_byte || !scopeSpelling r.language source region ||
        !ancestors.head?.any (·.containsSpan region) then throw (.invalidScope region)
    ancestors := region :: ancestors
    prior := region.start_byte
    if region.containsSite t.binding then declared := region
  -- The defining occurrence, including its initialization, is not a subsequent use.
  let sites := (accesses.filter fun access => access.site != t.binding).map (·.site)
  for site in sites do
    if !declared.containsSite site then throw (.outsideScope site)
  return ⟨declared, r.scopes, sites⟩

def assess (r scope source t) := (inspect r scope source t).map fun e => decide (meaning e)

theorem positive_iff (r scope source t) : assess r scope source t = .ok true ↔
    ∃ e, inspect r scope source t = .ok e ∧ meaning e :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r scope source t) : assess r scope source t = .ok false ↔
    ∃ e, inspect r scope source t = .ok e ∧ ¬ meaning e :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r scope source t reason) : assess r scope source t = .error reason ↔
    inspect r scope source t = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.VariableScope.Source
