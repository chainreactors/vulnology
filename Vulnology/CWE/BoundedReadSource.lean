import Vulnology.Theories.Material
import Vulnology.CWE.ProcessorOptimization
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput

namespace CWE.ProcessorOptimization.BoundedRead

structure Sites where
  check : Nat
  fence : Nat
  access : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  compiler : String
  compilerRevision : String
  target : String
  flags : List String
  function : String
  sites : Sites
  instructions : List String
  deriving Lean.FromJson

structure Review where
  scope : String
  sourceRevision : String
  reportRevision : String
  compilerRevision : String
  securityCritical : Option Bool
  barrierContract : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongCompiler | wrongScope | wrongSite | wrongCode | unknownCriticality | unknownContract
  deriving DecidableEq

def flags : List String := ["-std=c11","-x","c","-Werror","-O2","-S"]

def checked : List String := ["cmpq %rsi, %rdx","jae .LBB0_1"]

def access : String := "movzbl (%rdi,%rdx), %eax"

def rejected : List String := [".LBB0_1:","xorl %eax, %eax","retq"]

def admitted (instructions : List String) : Bool :=
  instructions == checked ++ ["lfence",access,"retq"] ++ rejected ||
    instructions == checked ++ [access,"retq"] ++ rejected

def fencedBeforeAccess (instructions : List String) : Bool :=
  instructions.take 4 == checked ++ ["lfence",access]

private def reads (source : String) (site : Nat) (text : String) : Bool :=
  SourceByteSpan.read ⟨site,site + text.utf8ByteSize⟩ source == some text

structure Evidence where
  critical : Bool
  fenced : Bool
  contract : Bool

def Evidence.sample (e : Evidence) : Sample := ⟨true,e.critical,e.fenced,e.contract⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-c-bounded-read/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.sourceRevision || r.function != "read_cell" then throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if r.compiler.isEmpty || !SourceDigest.isSha256 r.compilerRevision || r.compilerRevision != a.compilerRevision ||
      r.target != "x86_64-unknown-linux-gnu" || r.flags != flags then throw .wrongCompiler
  if a.scope != "speculative-bounds-check" then throw .wrongScope
  let s := r.sites
  if !(reads source s.check "if (index >= size)" && reads source s.fence "__builtin_ia32_lfence();" &&
      reads source s.access "return table[index];" && s.check < s.fence && s.fence < s.access) then throw .wrongSite
  if !admitted r.instructions then throw .wrongCode
  return ⟨← CheckedInput.require .unknownCriticality a.securityCritical,fencedBeforeAccess r.instructions,
    ← CheckedInput.require .unknownContract a.barrierContract⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.sample.finding
  decideMeaning _ := inferInstance

end CWE.ProcessorOptimization.BoundedRead
