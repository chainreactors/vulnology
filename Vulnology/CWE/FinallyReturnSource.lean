import Vulnology.Theories.Material
import Vulnology.CWE.CWE584ReturnInsideFinally
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceBracedBody
import Vulnology.Theories.CheckedAssessment

namespace CWE.FinallyReturnSource

structure Finalizer where
  site : Nat
  body : SourceByteSpan
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  body : SourceByteSpan
  finalizers : List Finalizer
  returns : List Nat
  deriving Lean.FromJson

structure Approval where
  scope : SourcePolicy.Scope
  reportRevision : String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | unsupportedLanguage | missingApproval | differentSource | differentReport | differentScope
  | invalidBody | oversizedInventory | invalidReturn (site : Nat) | invalidFinalizer (site : Nat)
  deriving DecidableEq

structure Evidence where
  blocks : List SourceByteSpan
  returns : List Nat

def Evidence.scope (e : Evidence) : FinallyScope SourceByteSpan Nat where
  finalizers := e.blocks
  returns := e.returns
  contains b s := b.containsSite s = true

private instance (e : Evidence) : DecidableRel e.scope.contains :=
  fun b s => inferInstanceAs (Decidable (b.containsSite s = true))

def Evidence.test (e : Evidence) := decide (ReturnInsideFinally e.scope)

def inspect (r : Report) (source sr rr : String) (approval : Option Approval) : Except Error Evidence := do
  if r.format != "witness-finally-returns-source/1" then throw .wrongFormat
  if r.language != "typescript" && r.language != "java" then throw .unsupportedLanguage
  let a ← CheckedInput.require .missingApproval approval
  if a.scope.revision != sr || r.source_sha256 != sr then throw .differentSource
  if a.reportRevision != rr then throw .differentReport
  if a.scope.language != r.language || a.scope.callable != r.function then throw .differentScope
  if !r.body.bracedBody source then throw .invalidBody
  if r.finalizers.length > 256 || r.returns.length > 256 then throw .oversizedInventory
  let mut prior := r.body.start_byte - 1
  for site in r.returns do
    if !(prior < site && site + 6 ≤ r.body.end_byte) || !SourceByteSpan.identifier source site "return" then
      throw (.invalidReturn site)
    prior := site
  prior := r.body.start_byte - 1
  let mut enclosing : List SourceByteSpan := []
  for f in r.finalizers do
    let b := f.body
    if !(prior < f.site && f.site + 7 < b.start_byte && b.end_byte < r.body.end_byte) ||
        !b.bracedBody source || !SourceByteSpan.identifier source f.site "finally" then throw (.invalidFinalizer f.site)
    enclosing := enclosing.dropWhile (·.end_byte < f.site)
    if enclosing.head?.any (fun outer => f.site < outer.start_byte || outer.end_byte ≤ b.end_byte) then
      throw (.invalidFinalizer f.site)
    enclosing := b :: enclosing
    prior := f.site
  return ⟨r.finalizers.map Finalizer.body, r.returns⟩

def assess (r source sr rr a) := (inspect r source sr rr a).map Evidence.test

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ReturnInsideFinally e.scope :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ ReturnInsideFinally e.scope :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.FinallyReturnSource
