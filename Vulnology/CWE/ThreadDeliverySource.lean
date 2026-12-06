import Vulnology.Theories.Material
import Vulnology.CWE.ThreadEntry
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ThreadDelivery

open PythonSource.FunctionReceipt

structure Sites where
  run : Nat
  start : Nat
  deriving Lean.FromJson
structure Trial where
  inlineCall : Bool
  site : Nat
  direct : String
  started : Bool
  onCaller : List Bool
  onWorker : List Bool
  deriving Lean.FromJson
structure Report extends Header where
  receiver : String
  sites : Sites
  trials : List Trial
  deriving Lean.FromJson
structure Review extends Approval where
  interpreterRevision : String
  inlineCall : Bool
  requiresStart : Option Bool
  deriving Lean.FromJson
inductive Error where
  | header (why : PythonSource.FunctionReceipt.Error) | differentInterpreter | differentBody | wrongReceiver
  | differentSites | incompleteCalls | wrongCallee | wrongThread | unknownContract
  deriving DecidableEq

structure Evidence where
  needsStart : Bool
  method : ThreadEntry

abbrev Evidence.violation (e : Evidence) :=
  CallsThreadRunInsteadOfStart (ThreadDispatch.observed True (e.needsStart = true) e.method) ()

instance (e : Evidence) : Decidable e.violation :=
  decidable_of_iff (True ∧ e.needsStart = true ∧ e.method = .run) (ThreadDispatch.observed_iff ..).symm

def Trial.method (t : Trial) (sites : Sites) : Except Error ThreadEntry := do
  if t.onCaller != [t.inlineCall] || t.onWorker != [!t.inlineCall] || t.started == t.inlineCall then
    throw .wrongThread
  match t.inlineCall, t.direct with
  | true, "run" => if t.site == sites.run then return .run else throw .differentSites
  | false, "start" => if t.site == sites.start then return .start else throw .differentSites
  | _, _ => throw .wrongCallee

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  (r.toHeader.check "witness-python-thread-delivery/1" source sr rr a.toApproval).mapError Error.header
  if r.python_sha256 != a.interpreterRevision then throw .differentInterpreter
  if r.receiver != "threading.Thread" then throw .wrongReceiver
  let before := "if inline:\n        "
  let between := "worker.run()\n    else:\n        "
  if r.parameters != ["worker","inline"] || (SourceByteSpan.mk r.bodySite source.utf8ByteSize).read source !=
      some (before ++ between ++ "worker.start()\n") then throw .differentBody
  if r.sites.run != r.bodySite + before.utf8ByteSize || r.sites.start != r.sites.run + between.utf8ByteSize then
    throw .differentSites
  let [direct,spawn] := r.trials | throw .incompleteCalls
  if !direct.inlineCall || spawn.inlineCall then throw .incompleteCalls
  let runMethod ← direct.method r.sites
  let startMethod ← spawn.method r.sites
  let needsStart ← CheckedInput.require .unknownContract a.requiresStart
  return ⟨needsStart, if a.inlineCall then runMethod else startMethod⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning := Evidence.violation
  decideMeaning _ := inferInstance

end CWE.ThreadDelivery
