import Vulnology.Theories.Material
import Vulnology.CWE.CWE395NullCatch
import Vulnology.CWE.JavaObjectMethod
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.SourceJsonObservation

namespace CWE.NullCatch.Java

open JavaObjectMethod

structure Reference where
  name : String
  binding : Nat
  site : Nat
  deriving Lean.FromJson

structure Guard where
  site : Nat
  reference : Reference
  nullSite : Nat
  deriving Lean.FromJson

structure Handler where
  site : Nat
  typeSite : Nat
  spelling : String
  nominal : String
  catchesNull : Bool
  resultSite : Nat
  result : Int
  deriving Lean.FromJson

structure Dereference extends Header where
  reference : Reference
  lengthSite : Nat
  deriving Lean.FromJson

structure Report extends Dereference where
  guard : Option (Option Guard)
  handler : Option (Option Handler)

instance : Lean.FromJson Report where
  fromJson? json := do
    return ⟨← Lean.fromJson? json, ← SourceJson.observedField json "guard", ← SourceJson.observedField json "handler"⟩

/-- The result contract states all values used to signal absence of this
parameter. An unknown contract and a known empty set have distinct meanings. -/
structure Review extends Approval where
  receiverBinding : Nat
  absenceReturns : Option (List Int)
  deriving Lean.FromJson

inductive Error where
  | source (reason : JavaObjectMethod.Error) | missingReview | wrongReceiver | unknownResultContract
  | missingGuardObservation | missingHandlerObservation
  | invalidBinding (site : Nat) | invalidGuard | invalidHandler | invalidResult
  deriving DecidableEq

private def Reference.check (v : Reference) (r : Header) (source : String) : Except Error Unit := do
  if v.binding ≤ r.methodSite || v.binding + v.name.utf8ByteSize ≥ r.body.start_byte ||
      !SourceByteSpan.identifier source v.binding v.name then throw (.invalidBinding v.binding)
  (r.token source r.methodSite v.site v.name).mapError Error.source

/-- The VM's null array-length fault has the platform NPE class. The compiler
reports whether the selected catch accepts it; the Java 17 nominal chain is
also checked so a class shadowing the spelling cannot acquire that meaning. -/
private def Handler.check (h : Handler) (r : Header) (source : String) (prior : Nat) : Except Error Unit := do
  (r.token source prior h.site "catch").mapError Error.source
  (r.token source h.site h.typeSite h.spelling).mapError Error.source
  let platform := ["java.lang.NullPointerException", "java.lang.RuntimeException", "java.lang.Exception", "java.lang.Throwable"]
  if (h.nominal != h.spelling && !("." ++ h.spelling).toList.isSuffixOf h.nominal.toList) ||
      h.catchesNull != platform.contains h.nominal then throw .invalidHandler
  let literal := toString h.result
  let last := h.resultSite + literal.utf8ByteSize
  let adjacent (atByte : Nat) :=
    ((SourceByteSpan.mk atByte (atByte + 1)).read source).any fun s =>
      s.toList.any fun c => c == '-' || c.isDigit
  if h.resultSite ≤ h.typeSite + h.spelling.utf8ByteSize || last ≥ r.body.end_byte ||
      adjacent (h.resultSite - 1) || adjacent last ||
      (SourceByteSpan.mk h.resultSite last).read source != some literal then throw .invalidResult

structure Evidence where
  receiver : Nat
  checked : Option Nat
  handler : Option Handler
  absence : List Int

def Evidence.strategy (e : Evidence) : Strategy Nat Handler where
  receiver := e.receiver
  prevents r := e.checked = some r
  onNull := e.handler.filter (·.catchesNull)
  detects h r := r = e.receiver ∧ h.result ∈ e.absence

def Evidence.violation (e : Evidence) := NullPointerExceptionCatchForDetection e.strategy

def check (e : Evidence) : Bool :=
  e.checked != some e.receiver && e.handler.any (fun h => h.catchesNull && e.absence.contains h.result)

theorem correct (e : Evidence) : check e = true ↔ e.violation := by
  cases handler : e.handler with
  | none => simp [check, Evidence.violation, NullPointerExceptionCatchForDetection, Evidence.strategy, handler]
  | some h =>
    cases accepts : h.catchesNull <;>
      simp [check, Evidence.violation, NullPointerExceptionCatchForDetection, Evidence.strategy, handler, accepts, Option.filter]

def inspect (r : Report) (source sr rr : String) (a : Option Review) : Except Error Evidence := do
  let review ← CheckedInput.require .missingReview a
  (r.check "witness-java-null-catch/1" source sr rr (some review.toApproval)).mapError Error.source
  r.reference.check r.toHeader source
  if r.reference.binding != review.receiverBinding then throw .wrongReceiver
  (r.token source r.reference.site r.lengthSite "length").mapError Error.source
  let absence ← CheckedInput.require .unknownResultContract review.absenceReturns
  let guard ← CheckedInput.require .missingGuardObservation r.guard
  let handler ← CheckedInput.require .missingHandlerObservation r.handler
  if let some g := guard then
    g.reference.check r.toHeader source
    (r.token source r.methodSite g.site "if").mapError Error.source
    (r.token source g.site g.nullSite "null").mapError Error.source
    if g.reference.site ≤ g.site || max g.reference.site g.nullSite ≥ r.reference.site then throw .invalidGuard
  if let some h := handler then h.check r.toHeader source r.lengthSite
  return ⟨r.reference.binding, guard.map (·.reference.binding), handler, absence⟩

def assess (r source sr rr a) := (inspect r source sr rr a).map check

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.NullCatch.Java
