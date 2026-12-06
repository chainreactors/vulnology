import Vulnology.Theories.Material
import Vulnology.CWE.PointerOrigin
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceInspectionRule

namespace CWE.PointerOrigin.Swatch
open PythonSource.FunctionReceipt

structure Sites where
  lookup : Nat
  guard : Nat
  miss : Nat
  conversion : Nat
  access : Nat
  observation : Nat
  result : Nat
  deriving Lean.FromJson

structure Read where
  slot : String
  value : Nat
  deriving Lean.FromJson, BEq

structure Trial where
  label : String
  trace : List Nat
  created : List String
  reads : List Read
  returned : Option Nat
  deriving Lean.FromJson

structure Report extends Header where
  driver : String
  sites : Sites
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  driver : String
  label : String
  operand : String
  provider : String
  trusted : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | source | driver | inventory
  | trace | pointer | readout | result | unknownLabel | operand | provider | unknownTrust
  deriving DecidableEq

inductive Operand where
  | selector (label : String) | cell (slot : String)
  deriving DecidableEq

abbrev Evidence := Observation String Operand String

def plans : List (String × Option Nat) := [("ochre", some 17), ("slate", some 29), ("unknown", none)]

private def Trial.check (t : Trial) (s : Sites) (value : Option Nat) : Except Error Unit := do
  let tail := if value.isSome then [s.conversion,s.access,s.observation,s.result] else [s.miss]
  if t.trace != [s.lookup,s.guard] ++ tail then throw .trace
  if t.created != value.toList.map (fun _ => t.label) then throw .pointer
  if t.reads != value.toList.map (fun v => ⟨t.label,v⟩) then throw .readout
  if t.returned != value then throw .result

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect r src sr rr a := do
    (r.toHeader.check "witness-python-swatch-cell/1" src sr rr a.toApproval).mapError Error.header
    let s := r.sites
    if s.lookup != r.bodySite || !r.toHeader.matchesStatements src ["label","catalogue","make_pointer","observe"] [
        (some s.lookup,"    ","cell = catalogue.get(label)"), (some s.guard,"    ","if cell is None:"),
        (some s.miss,"        ","return None"), (some s.conversion,"    ","pointer = make_pointer(cell)"),
        (some s.access,"    ","result = pointer.contents.value"),
        (some s.observation,"    ","observe(cell, pointer, result)"), (some s.result,"    ","return result")] then
      throw .source
    if !SourceDigest.isSha256 r.driver || r.driver != a.driver then throw .driver
    if r.trials.map Trial.label != plans.map Prod.fst then throw .inventory
    for (trial, (_, value)) in r.trials.zip plans do trial.check s value
    let t ← CheckedInput.require .unknownLabel (r.trials.find? (fun v => v.label == a.label))
    let (operand, provider) ← match a.operand with
      | "selector" => pure (Operand.selector t.label, "request")
      | "cell" => do
        let slot ← CheckedInput.require .operand t.created.head?
        pure (Operand.cell slot, "catalogue")
      | _ => throw .operand
    if provider != a.provider then throw .provider
    let trusted ← CheckedInput.require .unknownTrust a.trusted
    return ⟨(provider,operand), !trusted, t.created.head?.map (fun slot => (.cell slot,slot)),
      t.reads.head?.map (fun read => (read.slot,.read))⟩
  meaning e := UntrustedPointerDereference e.flow ()
  decideMeaning e := decidable_of_iff (e.linked = true) e.linked_iff

end CWE.PointerOrigin.Swatch
