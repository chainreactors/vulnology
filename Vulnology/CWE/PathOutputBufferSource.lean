import Vulnology.Theories.Material
import Vulnology.CWE.PathOutputBuffer
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceByteSpan

namespace CWE.PathOutput.Realpath

structure Report where
  format : String
  source_sha256 : String
  compiler : String
  driver : String
  binary : String
  maximum : Nat
  present : Bool
  absent : Bool
  capacity : Nat
  declaration : SourceByteSpan
  callee : SourceByteSpan
  operand : SourceByteSpan
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  compiler : String
  driver : String
  binary : String
  maximumBytes : Option Nat
  mode : String
  trial : String
  deriving Lean.FromJson

inductive Error where
  | source | report | tools | array | call | outputOperand | missingLimit
  | differentLimit | unsupportedContract | differentResolution | unknownTrial
  deriving DecidableEq

structure Evidence where
  capacity : Nat
  maximum : Nat
  fits : maximum ≤ capacity
  returnedOutput : Bool

def Evidence.call (e : Evidence) (c : FunctionContract Unit Unit Unit Bool) : FunctionUse Unit Unit Unit Unit Bool :=
  ⟨c, fun _ => True, fun _ _ _ _ result => result = e.returnedOutput⟩

def Evidence.output (e : Evidence) (sizes : Nat → Prop) : Buffers Unit Unit Unit :=
  ⟨fun _ => True, fun _ _ => some (), fun _ _ => e.capacity, fun _ _ => sizes⟩

/-- Quantifying over the independent risk contracts and feasible sizes leaves
actual path lengths and class-wide risk unconstrained by these two trials. -/
def Evidence.compatibleViolation (e : Evidence) :=
  ∃ c sizes, (∀ n, sizes n → n ≤ e.maximum) ∧
    PathManipulationWithoutMaximumBuffer (e.call c) (e.output sizes) ()

theorem Evidence.excludes (e : Evidence) : ¬ e.compatibleViolation := by
  rintro ⟨_, sizes, bound, _, f, _, short⟩
  exact bounded (p := e.output sizes) (r := ()) (f := f)
    (fun _ _ n possible => Nat.le_trans (bound n possible) e.fits) short

private def digestMatches (digest expected : String) := SourceDigest.isSha256 digest && digest == expected

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect r src sr rr a := do
    if !digestMatches sr a.sourceRevision || r.source_sha256 != sr then throw .source
    if r.format != "witness-c-realpath/1" || !digestMatches rr a.reportRevision then throw .report
    if !digestMatches r.compiler a.compiler || !digestMatches r.driver a.driver || !digestMatches r.binary a.binary then throw .tools
    if r.declaration.read src != some "char result[PATH_MAX]" then throw .array
    if r.callee.read src != some "realpath" then throw .call
    let arguments : SourceByteSpan := ⟨r.callee.end_byte, r.operand.start_byte⟩
    if arguments.read src != some "(name, " || r.operand.read src != some "result" then throw .outputOperand
    let limit ← CheckedInput.require .missingLimit a.maximumBytes
    if a.mode != "PATH_MAX-including-terminator" then throw .unsupportedContract
    if limit == 0 || r.maximum != limit then throw .differentLimit
    if !r.present || r.absent then throw .differentResolution
    let result ← match a.trial with
      | "present" => pure r.present
      | "absent" => pure r.absent
      | _ => throw .unknownTrial
    if same : r.capacity = limit then return ⟨r.capacity, limit, Nat.le_of_eq same.symm, result⟩ else throw .differentLimit
  meaning := Evidence.compatibleViolation
  decideMeaning e := .isFalse e.excludes

end CWE.PathOutput.Realpath
