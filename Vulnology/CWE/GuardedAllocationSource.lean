import Vulnology.Theories.Material
import Vulnology.CWE.GuardedAllocation
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput

namespace CWE.GuardedAllocation.C

structure Sites where
  stack : Nat
  stackWrite : Nat
  size : Nat
  heap : Nat
  allocatorOperand : Nat
  heapWrite : Nat
  release : Nat
  deriving DecidableEq, Lean.FromJson

structure Lowering where
  stackAddress : String
  amount : String
  extended : String
  allocated : String
  loaded : String
  heapAddress : String
  released : String
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  irRevision : String
  compiler : String
  target : String
  optimization : String
  entry : String
  names : List String
  stackExtent : Nat
  stackLimit : Nat
  rowLimit : Nat
  formula : Formula
  sites : Sites
  lowering : Lowering
  deriving Lean.FromJson

structure Selection where
  storage : Storage
  declaration : Nat
  write : Nat
  lifetime : String
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  irRevision : String
  selected : Selection
  sizeDeclaration : Option Nat
  minimum : Option Formula
  layoutBasis : Option String
  deriving Lean.FromJson

inductive Rule where | stack | heap | chain
inductive Error where
  | wrongFormat | wrongSource | wrongReport | wrongIR | unknownToolchain | wrongCallable | invalidSource
  | differentSites | differentLowering | unprovedStackBound | unprovedArithmeticBound
  | differentStorage | differentObject | differentLifetime | unconfirmedSizing | differentSizeDeclaration
  deriving DecidableEq

private def Report.canonical (r : Report) (rows idx value localName size heap : String) : String × Sites :=
  let stack := "void " ++ r.entry ++ "(unsigned int " ++ rows ++ ", unsigned int " ++ idx ++
    ", unsigned char " ++ value ++ ") {\n    volatile unsigned char "
  let stackWrite := stack ++ localName ++ "[" ++ toString r.stackExtent ++ "];\n    if (" ++ idx ++
    " < " ++ toString r.stackLimit ++ "u) "
  let sizePrefix := stackWrite ++ localName ++ "[" ++ idx ++ "] = " ++ value ++ ";\n    if (" ++ rows ++
    " > " ++ toString r.rowLimit ++ "u) return;\n    unsigned int "
  let allocation := sizePrefix ++ size ++ " = " ++ rows ++ " * " ++ toString r.formula.stride ++ "u + " ++
    toString r.formula.extra ++ "u;\n    unsigned char *"
  let operand := allocation ++ heap ++ " = (unsigned char *)__builtin_malloc("
  let heapWrite := operand ++ size ++ ");\n    if (" ++ heap ++ " == 0) return;\n    if (" ++ idx ++ " < " ++ size ++ ") "
  let release := heapWrite ++ heap ++ "[" ++ idx ++ "] = " ++ value ++ ";\n    __builtin_free("
  (release ++ heap ++ ");\n}\n", ⟨stack.utf8ByteSize,stackWrite.utf8ByteSize,sizePrefix.utf8ByteSize,
    allocation.utf8ByteSize,operand.utf8ByteSize,heapWrite.utf8ByteSize,release.utf8ByteSize⟩)

/-- The compiler distinguishes the stack array from the stack slot that holds
a heap pointer. Trace the allocation operand, pointee stores and release in IR. -/
private def Report.storageIR (r : Report) (ir array size heap : String) : Bool := Id.run do
  let .ok lines := SourcePhysicalLines.physicalLines ir | return false
  let [header] := lines.filter (fun line => "define ".toList.isPrefixOf line) | return false
  let v := r.lowering
  let ssa := [v.stackAddress,v.amount,v.extended,v.allocated,v.loaded,v.heapAddress,v.released]
  let starts (s : String) := lines.any (("  " ++ s).toList.isPrefixOf ·)
  let storeByte (op dest : String) := lines.any (fun line =>
    ("  store " ++ op ++ "i8 %").toList.isPrefixOf line && (", ptr " ++ dest ++ ", align 1").toList.reverse.isPrefixOf line.reverse)
  let gep (result element base : String) :=
    let instruction := result ++ " = getelementptr inbounds "
    let pointer := element ++ ", ptr " ++ base ++ ", i64 "
    starts (instruction ++ pointer) || starts (instruction ++ "nuw " ++ pointer)
  let arr := "[" ++ toString r.stackExtent ++ " x i8]"
  return ssa.Nodup && ssa.all (fun n => n.toList.head? == some '%' && n.length > 1 &&
      (n.toList.drop 1).all (fun c => c.isAlphanum || c == '_' || c == '.')) &&
    (("define dso_local void @" ++ r.entry ++ "(").toList.isPrefixOf header ||
      ("define void @" ++ r.entry ++ "(").toList.isPrefixOf header) &&
    lines.contains ("target triple = \"" ++ r.target ++ "\"").toList &&
    starts ("%" ++ array ++ " = alloca " ++ arr ++ ", align ") && gep v.stackAddress arr ("%" ++ array) &&
    storeByte "volatile " v.stackAddress && starts (v.amount ++ " = load i32, ptr %" ++ size ++ ", align 4") &&
    lines.contains ("  " ++ v.extended ++ " = zext i32 " ++ v.amount ++ " to i64").toList &&
    starts (v.allocated ++ " = call ptr @malloc(i64 noundef " ++ v.extended ++ ")") &&
    starts ("store ptr " ++ v.allocated ++ ", ptr %" ++ heap ++ ", align ") &&
    starts (v.loaded ++ " = load ptr, ptr %" ++ heap ++ ", align ") && gep v.heapAddress "i8" v.loaded &&
    storeByte "" v.heapAddress && starts (v.released ++ " = load ptr, ptr %" ++ heap ++ ", align ") &&
    starts ("call void @free(ptr noundef " ++ v.released ++ ")")

def Rule.Facts : Rule → Type | .stack | .heap => Program | .chain => Program × Formula

def Rule.violates : (r : Rule) → r.Facts → Request → Prop
  | .stack, p => StackBufferOverflow p.buffers
  | .heap, p => HeapBufferOverflow p.buffers
  | .chain, (p,required) => IntegerOverflowToBufferOverflow (p.chain required)

def Rule.condition : (r : Rule) → r.Facts → Request → Prop
  | .stack, p => p.stackCriterion
  | .heap, p => p.heapCriterion
  | .chain, (p,need) => p.chainCriterion need

def Rule.program : (r : Rule) → r.Facts → Program
  | .stack, p | .heap, p => p
  | .chain, (p,_) => p

def Rule.origin : Rule → Storage | .stack => .stack | .heap | .chain => .heap

def Rule.write (rule : Rule) (e : rule.Facts) (q : Request) :=
  (rule.program e).buffers.access.writes q ⟨q,rule.origin⟩ q.index.toNat

def Rule.writes (rule : Rule) (e : rule.Facts) (q : Request) : Bool :=
  let p := rule.program e
  match rule.origin with
  | .stack => q.index.toNat < p.stackLimit
  | .heap => q.rows.toNat ≤ p.rowLimit && q.allocated && q.index.toNat < (p.evaluated q).toNat

theorem Rule.writes_iff (r : Rule) (e : r.Facts) (q : Request) : r.writes e q = true ↔ r.write e q := by
  cases r <;> simp [writes,write,program,origin,Program.buffers,Program.store,Program.live,Program.reached,and_assoc]

/-- Source-certified criteria and exclusions quantify over every input, every
activation and both allocator outcomes. -/
def Rule.Certified (r : Rule) (e : r.Facts) : Prop :=
  (∀ q, r.violates e q ↔ r.condition e q) ∧ (∀ q, ¬ r.violates e q)

theorem Rule.certificate (r : Rule) (e : r.Facts) : r.Certified e := by
  cases r with
  | stack => exact ⟨e.stack_iff,e.stack_safe⟩
  | heap => exact ⟨e.heap_iff,e.heap_safe⟩
  | chain => exact ⟨e.1.chain_iff e.2,e.1.chain_safe e.2⟩

def inspect (rule : Rule) (r : Report) (src ir sr rr irRev : String) (a : Review) : Except Error rule.Facts := do
  if r.format != "witness-clang-guarded-allocation/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.sourceRevision != sr || a.scope.revision != sr then throw .wrongSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .wrongReport
  if !SourceDigest.isSha256 irRev || r.irRevision != irRev || a.irRevision != irRev then throw .wrongIR
  if !SourceDigest.isSha256 r.compiler || r.target != "x86_64-unknown-linux-gnu" || r.optimization != "O0" then
    throw .unknownToolchain
  if a.scope.language != "c" || a.scope.callable != r.entry then throw .wrongCallable
  let [rows,idx,value,localName,size,heap] := r.names | throw .invalidSource
  let names := r.entry :: r.names
  if !names.Nodup || !names.all (fun n => SourceByteSpan.identifier n 0 n) then throw .invalidSource
  let (program, sites) := r.canonical rows idx value localName size heap
  if src != program then throw .invalidSource
  if r.sites != sites then throw .differentSites
  if !r.storageIR ir localName size heap then throw .differentLowering
  let origin := rule.origin
  if a.selected.storage != origin then throw .differentStorage
  let (decl, write) := match origin with | .stack => (sites.stack,sites.stackWrite) | .heap => (sites.heap,sites.heapWrite)
  if (decl,write) != (a.selected.declaration,a.selected.write) then throw .differentObject
  if a.selected.lifetime != "same function activation" then throw .differentLifetime
  if proof : r.stackLimit ≤ r.stackExtent then
    if bounded : r.rowLimit * r.formula.stride + r.formula.extra ≤ 4294967295 then
      let p : Program := ⟨r.stackExtent,r.stackLimit,r.rowLimit,r.formula,proof,bounded⟩
      match rule with
      | .stack => return p
      | .heap => return p
      | .chain =>
        if a.sizeDeclaration != some sites.size then throw .differentSizeDeclaration
        let basis ← CheckedInput.require .unconfirmedSizing a.layoutBasis
        if basis.toList.all Char.isWhitespace then throw .unconfirmedSizing
        return (p, ← CheckedInput.require .unconfirmedSizing a.minimum)
    else throw .unprovedArithmeticBound
  else throw .unprovedStackBound

theorem verified_write (r : Rule) {inspection : Except Error r.Facts} (q : Request) {seen : Bool}
    (ok : inspection.map (fun e => r.writes e q) = .ok seen) :
    ∃ e, inspection = .ok e ∧ r.Certified e ∧ (seen = true ↔ r.write e q) := by
  cases inspection with
  | ok e =>
    have value : r.writes e q = seen := Except.ok.inj ok
    exact ⟨e,rfl,r.certificate e,value ▸ r.writes_iff e q⟩
  | error reason => contradiction

end CWE.GuardedAllocation.C
