import Vulnology.Theories.Material
import Vulnology.CWE.LoopInputValidation
import Vulnology.Theories.PythonSourceSpan
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest

namespace CWE.LoopInput.Python

structure Parameter where
  name : String
  site : Nat
  deriving Lean.FromJson

structure Stages where
  reject : Nat
  increment : Nat
  done : Nat
  deriving Lean.FromJson

structure Comparison where
  site : Nat
  origin : Nat
  value : Nat
  against : Nat
  greater : Bool
  deriving Lean.FromJson, BEq

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  parameters : List Parameter
  bound : String
  counter : String
  gateSite : Nat
  conditionSite : Nat
  stages : Stages
  first : Nat
  other : Nat
  gate : Bool
  change : Bool
  cap : Nat
  comparisons : List Comparison
  trace : List Nat
  returned : Nat
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  inputSite : Nat
  received : Option Bool
  required : Option Bool
  maximum : Option Nat
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | unknownCompiler | differentScope | differentSource | differentReport
  | invalidSource | unknownInput | missingOrigin | missingRequirement | missingMaximum
  | outsideReplay | differentComparisons | differentTrace | differentReturn
  deriving DecidableEq

private def Report.matchesSource (r : Report) (source : String) : Bool := Id.run do
  let [a, b, g, c, k] := r.parameters | return false
  if !((r.parameters.map Parameter.name) ++ [r.bound, r.counter]).Nodup then return false
  let s := r.stages
  let pairs := [(0, r.entrySite, "def"), (r.entrySite, a.site, r.entry ++ "("),
    (a.site, b.site, a.name ++ ","), (b.site, g.site, b.name ++ ","), (g.site, c.site, g.name ++ ","),
    (c.site, k.site, c.name ++ ","), (k.site, r.gateSite, k.name ++ "):" ++ r.bound ++ "=" ++
      a.name ++ "if" ++ g.name ++ ":if"),
    (r.gateSite, s.reject, r.bound ++ ">" ++ k.name ++ ":"),
    (s.reject, r.conditionSite, "return0if" ++ c.name ++ ":" ++ r.bound ++ "=" ++ b.name ++
      r.counter ++ "=0while" ++ r.counter ++ "<"),
    (r.conditionSite, s.increment, r.bound ++ ":"), (s.increment, s.done, r.counter ++ "+=1")]
  let tokens : List Parameter := [⟨r.entry, r.entrySite⟩, ⟨r.bound, r.gateSite⟩, ⟨r.bound, r.conditionSite⟩,
    ⟨r.counter, s.increment⟩, ⟨"return", s.reject⟩, ⟨"return", s.done⟩]
  return pairs.all (fun (start, stop, text) => PythonSource.codeBetween source start stop text) &&
    PythonSource.codeToEnd source s.done ("return" ++ r.counter) &&
    (r.parameters ++ tokens).all (fun p => SourceByteSpan.identifier source p.site p.name)

structure Evidence where
  controls : Bool
  received : Bool
  required : Bool
  amount : Nat
  maximum : Nat
  decision : Option Bool

abbrev Evidence.model (e : Evidence) : LoopInput Unit Unit where
  controls _ _ := e.controls = true
  validation _ := ⟨⟨fun _ => True, fun _ => e.received = true, fun _ => e.required = true,
    fun _ => e.decision⟩, fun _ => e.amount ≤ e.maximum⟩

abbrev Evidence.meaning (e : Evidence) := UncheckedInputForLoopCondition e.model () ()

def Evidence.check (e : Evidence) : Bool :=
  e.controls && e.received && e.required && e.decision != some (decide (e.amount ≤ e.maximum))

private theorem check_correct (e : Evidence) : e.check = true ↔ e.meaning := by
  cases h : e.decision with
  | none =>
    simp [Evidence.check, Evidence.meaning, UncheckedInputForLoopCondition, ImproperInputValidation,
      InputValidation.Applies, InputValidation.Correct, Evidence.model, Decision.Correct, h, and_assoc]
  | some b =>
    cases b <;> by_cases ok : e.amount ≤ e.maximum <;>
      simp [Evidence.check, Evidence.meaning, UncheckedInputForLoopCondition, ImproperInputValidation,
        InputValidation.Applies, InputValidation.Correct, Evidence.model, Decision.Correct, Decision.Agrees, h, ok, and_assoc]

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-python-loop-quota/1" then throw .wrongFormat
  if !SourceDigest.isSha256 r.python_sha256 then throw .unknownCompiler
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if a.scope.language != "python" || a.scope.callable != r.entry then throw .differentScope
  if !r.matchesSource source then throw .invalidSource
  let first :: other :: _ := r.parameters | throw .invalidSource
  if a.inputSite != first.site && a.inputSite != other.site then throw .unknownInput
  let received ← CheckedInput.require .missingOrigin a.received
  let required ← CheckedInput.require .missingRequirement a.required
  let maximum ← CheckedInput.require .missingMaximum a.maximum
  if r.first > 4 || r.other > 4 || r.cap > 4 then throw .outsideReplay
  let rejected := r.gate && decide (r.first > r.cap)
  let origin := if r.change then other.site else first.site
  let bound := if r.change then r.other else r.first
  let gate : List Comparison := if r.gate then [⟨r.gateSite, first.site, r.first, r.cap, decide (r.first > r.cap)⟩] else []
  let reads : List Comparison := if rejected then [] else (List.range (bound + 1)).map fun i =>
    ⟨r.conditionSite, origin, bound, i, decide (bound > i)⟩
  if r.comparisons != gate ++ reads then throw .differentComparisons
  if r.trace != (if rejected then [r.stages.reject] else List.replicate bound r.stages.increment ++ [r.stages.done]) then
    throw .differentTrace
  if r.returned != (if rejected then 0 else bound) then throw .differentReturn
  let decision := if r.gate && a.inputSite == first.site then some (!rejected) else none
  return ⟨!rejected && a.inputSite == origin, received, required,
    if a.inputSite == first.site then r.first else r.other, maximum, decision⟩

def assess (r source sr rr a) := (inspect r source sr rr a).map Evidence.check

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ check_correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ check_correct

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.LoopInput.Python
