import Vulnology.Theories.Material
import Vulnology.CWE.ConditionalDesign
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.ConditionalDesign.Swatch
open PythonSource.FunctionReceipt

structure Input where
  color : String
  grouped : Bool
  deriving Lean.FromJson, BEq

structure Trial extends Input where
  wire : String
  deriving Lean.FromJson

structure Report extends Header where
  trials : List Trial
  deriving Lean.FromJson

structure Obligation extends Input where
  purpose : String
  result : String
  effects : List String
  deriving Lean.FromJson

structure Review extends Approval where
  pythonRevision : String
  boundary : String
  selected : Option Input
  expected : Option Obligation
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | wrongSource | wrongInterpreter | unverifiedReceipt
  | unknownContext | unknownInput | ambiguousInput | unknownObligation | otherInput | otherPurpose
  | unknownEffects | differentResult
  deriving DecidableEq

structure Evidence where
  actual : String
  approved : String
  exactResult : actual = approved

/-- Even an arbitrary hypothesis about intent, appearance or concealment cannot
supply a disruptive path in this completely reviewed public-return computation. -/
def Evidence.finding (e : Evidence) : Prop := ∃ intent appearance hidden : Prop,
  LogicOrTimeBomb (pureResult e.actual e.approved intent appearance hidden) ()

theorem Evidence.excludes (e : Evidence) : ¬ e.finding := by
  rintro ⟨intent,appearance,hidden,bad⟩
  exact exact_public_result e.exactResult intent appearance hidden bad

def exclusion : SourceInspection.Rule Report Review Error Evidence where
  inspect r source sr rr a := do
    (r.toHeader.check "witness-python-swatch-line/1" source sr rr a.toApproval).mapError .header
    -- This exact file was admitted by the existing complete-AST swatch replay.
    if sr != "623253957394ab7b404c7f59c0f60ff07e2021e0888af4c8b51a6d23d0fbc32d" then throw .wrongSource
    if r.python_sha256 != a.pythonRevision then throw .wrongInterpreter
    if rr != "c69f1c52f7fd27cb5d9e41e8025f37a78dc1369d6db0ffc088c143592beb1bd2" then throw .unverifiedReceipt
    if a.boundary != "return-from-reviewed-formatter" then throw .unknownContext
    let i ← CheckedInput.require .unknownInput a.selected
    let t ← CheckedInput.lookupUnique .unknownInput .ambiguousInput i (r.trials.map fun t => (t.toInput,t))
    let o ← CheckedInput.require .unknownObligation a.expected
    if o.toInput != i then throw .otherInput
    if o.purpose != "render-public-palette-text" then throw .otherPurpose
    if o.effects != ["return-public-string"] then throw .unknownEffects
    if same : t.wire = o.result then return ⟨t.wire,o.result,same⟩ else throw .differentResult
  meaning := Evidence.finding
  decideMeaning e := .isFalse e.excludes

end CWE.ConditionalDesign.Swatch
