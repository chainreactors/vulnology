import Vulnology.Theories.Material
import Vulnology.CWE.RegisterForecast
import Vulnology.CWE.FiniteRegister
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.PaletteRegister
open PrngRegister PythonSource.FunctionReceipt

structure Trial where
  state : Nat
  idle : Nat × Option Nat
  first : Nat × Nat
  second : Nat × Nat
  deriving Lean.FromJson

structure Report extends Header where
  cells : List (Nat × Nat)
  rows : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  interpreterRevision : String
  cells : List (Nat × Nat)
  domain : Option String
  role : Option String
  active : Option Bool
  previousVisible : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (why : PythonSource.FunctionReceipt.Error) | differentInterpreter | differentBody
  | differentCells | invalidRegister | unknownDomain | unknownRole | unknownActivation | unknownVisibility
  | incompleteTrials | differentIdle | differentTransition
  deriving DecidableEq

structure Wheel where
  cells : List (Nat × Nat)
  closed : ∀ c ∈ cells, c.1 < cells.length

def Wheel.next (w : Wheel) (s : Fin w.cells.length) : Fin w.cells.length :=
  ⟨w.cells[s.val].1, w.closed _ (List.getElem_mem s.isLt)⟩

def Wheel.value (w : Wheel) (s : Fin w.cells.length) := w.cells[s.val].2

structure Evidence where
  wheel : Wheel
  active : Bool
  pseudo : Bool

structure ForecastEvidence extends Evidence where
  visible : Bool

def ForecastEvidence.table (e : ForecastEvidence) : Observations where
  rows := (List.finRange e.wheel.cells.length).map fun s =>
    ([e.wheel.value s], e.wheel.value (e.wheel.next s))
  visible _ := e.visible
  random := e.pseudo

def ForecastEvidence.predictable (e : ForecastEvidence) := forecast e.table e.active

def Evidence.periodic (e : Evidence) : Prop :=
  e.active = true ∧ e.pseudo = true ∧ ∀ s : Fin e.wheel.cells.length,
    ∃ i j, i < j ∧ j ≤ e.wheel.cells.length ∧ ∀ k,
      e.wheel.value (stateAt e.wheel.next s (i+k)) = e.wheel.value (stateAt e.wheel.next s (j+k))

theorem Evidence.periodic_iff (e : Evidence) : e.periodic ↔ e.active = true ∧ e.pseudo = true := by
  refine ⟨fun h => ⟨h.1,h.2.1⟩, fun ⟨on,rng⟩ => ⟨on,rng,fun s => ?_⟩⟩
  simpa using repeated_outputs e.wheel.next e.wheel.value s (List.finRange _)
    (fun i => by simp [List.finRange])

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  (r.toHeader.check "witness-python-palette-register/1" source sr rr a.toApproval).mapError Error.header
  if a.interpreterRevision != r.python_sha256 then throw .differentInterpreter
  if r.entry != "advance" || r.parameters != ["state","cells","active"] ||
      source != "def advance(state, cells, active):\n    if active:\n        return cells[state]\n    return state, None\n" then
    throw .differentBody
  if r.cells != a.cells then throw .differentCells
  if r.cells.isEmpty || r.cells.length > 16 || r.cells.any (fun c => c.2 >= 256) then throw .invalidRegister
  if h : ∀ c ∈ r.cells, c.1 < r.cells.length then
    let wheel : Wheel := ⟨r.cells,h⟩
    if r.rows.map Trial.state != List.range r.cells.length then throw .incompleteTrials
    for (s,trial) in (List.finRange r.cells.length).zip r.rows do
      if trial.idle != (s.val,none) then throw .differentIdle
      if trial.first != r.cells[s.val] || trial.second != r.cells[(wheel.next s).val] then throw .differentTransition
    if a.domain != some "all initial cells possible; fixed transitions without reseeding" then throw .unknownDomain
    let pseudo ← match a.role with
      | some "pseudorandom simulation draws" => pure true
      | some "scheduled animation frames" => pure false
      | _ => throw .unknownRole
    return ⟨wheel, ← CheckedInput.require .unknownActivation a.active, pseudo⟩
  else throw .invalidRegister

def rule : SourceInspection.Rule Report Review Error ForecastEvidence where
  inspect r source sr rr a := do
    return ⟨← inspect r source sr rr a, ← CheckedInput.require .unknownVisibility a.previousVisible⟩
  meaning := ForecastEvidence.predictable
  decideMeaning e := inferInstanceAs (Decidable (forecast e.table e.active))

def periodRule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning := Evidence.periodic
  decideMeaning e := decidable_of_iff _ e.periodic_iff.symm

end CWE.PaletteRegister
