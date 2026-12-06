import Vulnology.Theories.Material
import Vulnology.Theories.JavacIdentity
import Vulnology.Theories.SourceBracedBody
import Vulnology.Theories.CheckedInput

namespace CWE.JavaObjectMethod

inductive Role where | ordinary | cloneMethod | finalizer
  deriving DecidableEq, Lean.FromJson

structure Signature where
  owner : String
  name : String
  arity : Nat
  deriving BEq, DecidableEq, Lean.FromJson

def Signature.valid (s : Signature) : Bool := !s.owner.isEmpty && !s.name.isEmpty && s.arity ≤ 255

structure Symbol extends Signature where
  role : Role
  deriving Lean.FromJson

def Symbol.valid (s : Symbol) : Bool :=
  s.toSignature.valid && match s.role with
    | .ordinary => true
    | .cloneMethod => s.name == "clone" && s.arity == 0
    | .finalizer => s.name == "finalize" && s.arity == 0

structure Header where
  format : String
  source_sha256 : String
  compiler : Compiler
  method : Symbol
  methodSite : Nat
  body : SourceByteSpan
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  reportRevision : String
  method : Signature
  compiler : Compiler
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingApproval | differentSource | differentReport | differentCompiler | differentMethod
  | invalidHeader | invalidSite (site : Nat) | invalidSymbol (site : Nat) | unorderedSite (site : Nat)
  | missingBinding (site : Nat) | differentBinding (site : Nat) | oversizedInventory
  | missingParameterTypes (site : Nat) | invalidParameterTypes (site : Nat)
  deriving DecidableEq

def Header.check (r : Header) (format source sr rr : String) (approval : Option Approval) : Except Error Unit := do
  if r.format != format then throw .wrongFormat
  let a ← CheckedInput.require .missingApproval approval
  if !SourceDigest.isSha256 sr || a.sourceRevision != sr || r.source_sha256 != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !r.compiler.matches a.compiler 4 then throw .differentCompiler
  if r.method.toSignature != a.method then throw .differentMethod
  if !r.method.valid || !r.body.bracedBody source || r.methodSite + r.method.name.utf8ByteSize ≥ r.body.start_byte ||
      !SourceByteSpan.identifier source r.methodSite r.method.name then throw .invalidHeader

/-- Sites come from the attributed tree. Each checked token must lie wholly
inside the same selected body and must follow the previous site. -/
def Header.token (r : Header) (source : String) (prior site : Nat) (name : String) : Except Error Unit := do
  if site ≤ prior then throw (.unorderedSite site)
  if site < r.body.start_byte || site + name.utf8ByteSize > r.body.end_byte ||
      !SourceByteSpan.identifier source site name then throw (.invalidSite site)

end CWE.JavaObjectMethod
