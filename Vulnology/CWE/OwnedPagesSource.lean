import Vulnology.Theories.Material
import Vulnology.CWE.OwnedPages
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.OwnedPages.Python

open PythonSource.FunctionReceipt ResourceTrace

structure Sites where
  allocate : Nat
  alias : Nat
  write : Nat
  seek : Nat
  read : Nat
  close : Nat
  deriving Lean.FromJson

structure Page where
  generation : Nat
  addressClass : Nat
  actions : List String
  deriving Lean.FromJson

structure Trial where
  first : Bool
  second : Bool
  pages : List Page
  trace : List Nat
  total : Nat
  deriving Lean.FromJson

structure Receipt extends Header where
  allocator : String
  sites : Sites
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  allocator : Option String
  deriving Lean.FromJson

inductive Error where
  | header (e : PythonSource.FunctionReceipt.Error) | wrongAllocator | unknownAllocator | differentBody
  | incompleteInputs | incompletePages | differentGeneration | differentBase | missingCloseCall | missingCompletion
  | differentOperations | differentTrace | differentContents
  deriving DecidableEq

private def Receipt.matches (r : Receipt) (source : String) : Bool :=
  let s := r.sites
  let lines : List (Option Nat × String × String) := [
    (some r.bodySite, "    ", "total = 0"), (none, "    ", "for read in (first, second):"),
    (some s.allocate, "        ", "page = allocate()"), (none, "        ", "try:"),
    (some s.alias, "            ", "alias = page"), (some s.write, "            ", "alias.write(b\"A\")"),
    (none, "            ", "if read:"), (some s.seek, "                ", "alias.seek(0)"),
    (some s.read, "                ", "total += alias.read(1)[0]"), (none, "        ", "finally:"),
    (some s.close, "            ", "page.close()"), (none, "    ", "return total")]
  r.toHeader.matchesStatements source ["first","second","allocate"] lines

/-- Alias assignment is an observed Python line. Native method entry and the
return of close are observed separately. Both projections use the same actions. -/
private def nativeName : Action → Option String
  | .allocate => some "allocate" | .alias => none | .write => some "write" | .seek => some "seek"
  | .read => some "read" | .closeCall => some "close-call" | .released => some "released"

private def lineSite (s : Sites) : Action → Option Nat
  | .allocate => some s.allocate | .alias => some s.alias | .write => some s.write | .seek => some s.seek
  | .read => some s.read | .closeCall => some s.close | .released => none

private def Page.check (p : Page) (gen : Nat) (read : Bool) : Except Error Unit := do
  if p.generation != gen then throw .differentGeneration
  if p.addressClass > gen then throw .differentBase
  if !p.actions.contains "close-call" then throw .missingCloseCall
  if !p.actions.contains "released" then throw .missingCompletion
  if p.actions != (OwnedPages.actions read).filterMap nativeName then throw .differentOperations

def Trial.check (s : Sites) (t : Trial) : Except Error Unit := do
  let [first,second] := t.pages | throw .incompletePages
  first.check 0 t.first
  second.check 1 t.second
  if t.trace != (actions t.first ++ actions t.second).filterMap (lineSite s) then throw .differentTrace
  if t.total != (if t.first then 65 else 0) + (if t.second then 65 else 0) then throw .differentContents

abbrev inputs := [(false,false),(false,true),(true,false),(true,true)]

structure Evidence where
  sites : Sites
  trials : List Trial
  complete : trials.map (fun t => (t.first,t.second)) = inputs
  checked : trials.forM (Trial.check sites) = .ok ()

theorem Evidence.has_trial (e : Evidence) (a b : Bool) :
    ∃ t ∈ e.trials, (t.first,t.second) = (a,b) := by
  apply List.mem_map.mp
  rw [e.complete]
  cases a <;> cases b <;> decide

def inspect (r : Receipt) (source sr rr : String) (a : Review) : Except Error Evidence := do
  (r.toHeader.check "witness-python-owned-pages/1" source sr rr a.toApproval).mapError Error.header
  let allocator ← CheckedInput.require .unknownAllocator a.allocator
  if allocator != "mmap.mmap(-1,1)" || r.allocator != allocator then throw .wrongAllocator
  if !r.matches source then throw .differentBody
  if domain : r.trials.map (fun t => (t.first,t.second)) = inputs then
    match checked : r.trials.forM (Trial.check r.sites) with
    | .error reason => throw reason
    | .ok () => return ⟨r.sites,r.trials,domain,checked⟩
  else throw .incompleteInputs

inductive Facet where | doubleFree | useAfterFree

def Facet.violation (f : Facet) (e : Evidence) : Prop :=
  ∃ t ∈ e.trials, ∃ (base₀ base₁ : Nat) (log : List Record), log.Sublist (schedule t.first t.second base₀ base₁) ∧
    ∃ (generation : Nat) (moment : Fin log.length), match f with
      | .doubleFree => DoubleFree (ResourceExamples.memory log) generation moment
      | .useAfterFree => UseAfterFree (ResourceExamples.memory log) generation moment

private theorem no_violation (f : Facet) (e : Evidence) : ¬ f.violation e := by
  rintro ⟨t, _, b₀, b₁, log, sub, g, when, bad⟩
  have run : Admitted log := ⟨t.first,t.second,b₀,b₁,sub⟩
  cases f with
  | doubleFree => exact no_double_free run g when bad
  | useAfterFree => exact no_use_after_free run g when bad

def rule (facet : Facet) : SourceInspection.Rule Receipt Review Error Evidence where
  inspect := inspect
  meaning := facet.violation
  decideMeaning e := .isFalse (no_violation facet e)

end CWE.OwnedPages.Python
