import Vulnology.Theories.Material
import Vulnology.CWE.CodeResourceAccess
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.PythonIdentifier

namespace CWE.NamespaceAccess
open PythonSource.FunctionReceipt

inductive Operation where | read | write
  deriving Lean.FromJson, DecidableEq
inductive Owner where | module | object
  deriving Lean.FromJson, DecidableEq

structure LoopSites where
  loop : Nat
  gate : Nat
  access : Nat
  deriving Lean.FromJson

private def requiredField {α : Type} [Lean.FromJson α] (json : Lean.Json) (key : String) : Except String α :=
  json.getObjVal? key >>= Lean.fromJson?

structure Sites extends LoopSites where
  start : Option Nat
  finish : Option Nat

instance : Lean.FromJson Sites where
  fromJson? json := do
    return ⟨← Lean.fromJson? json, ← requiredField json "start", ← requiredField json "finish"⟩

structure Invocation extends Header where
  operation : Operation
  key : String
  «local» : String
  sites : Sites
  owner : Owner
  live : Bool
  members : List String
  keys : List String
  allowed : List String
  before : List Nat
  after : List Nat
  namespaceAfter : List Nat
  trace : List Nat
  deriving Lean.FromJson

structure Report extends Invocation where
  literal : Option String
  returned : Option (List Nat)

/-- A dynamic operand and the absence of a return value are explicit replay observations. -/
instance : Lean.FromJson Report where
  fromJson? json := do
    return ⟨← Lean.fromJson? json, ← requiredField json "literal", ← requiredField json "returned"⟩

structure Right where
  actor : String
  member : String
  operation : Operation
  allowed : Bool
  deriving Lean.FromJson

structure BindingReview extends Approval where
  owner : Owner
  live : Bool
  members : List String
  keys : List String
  allowed : List String
  site : Nat
  target : String
  deriving Lean.FromJson

structure Review extends BindingReview where
  actor : String
  rights : List Right
  managed : Option Bool
  upstream : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error)
  | invalidProgram | differentInvocation | invalidMembers | unknownMember | differentSite
  | wrongStart | wrongOwnerState | wrongNamespace | wrongReturn | wrongTrace
  | unknownRight | ambiguousRight | missingReview (field : String)
  deriving DecidableEq

private def label (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 16 && s.toList.all (fun c => 'a' ≤ c && c ≤ 'z')

private def localName (s : String) : Bool :=
  PythonSource.identifier s && s.length ≤ 24 && s.toList.head?.any (fun c => 'a' ≤ c && c ≤ 'z') &&
    s.toList.all (fun c => c == '_' || ('a' ≤ c && c ≤ 'z'))

private def Report.checkProgram (r : Report) (source : String) : Except Error Unit := do
  let [space,items,allowed] := r.parameters | throw .invalidProgram
  let names := r.key :: r.local :: r.parameters
  if !names.Nodup || !(r.entry :: names).all PythonSource.identifier ||
      !localName r.key || !localName r.local || !r.literal.all label then throw .invalidProgram
  let operand := match r.literal with | none => r.key | some value => "\"" ++ value ++ "\""
  let slot := space ++ "[" ++ operand ++ "]"
  let s := r.sites
  let lines : List (Nat × String × Option Nat) ← match r.operation with
    | .read => pure [(4,r.local ++ " = []",s.start),(4,"for " ++ r.key ++ " in " ++ items ++ ":",some s.loop),
        (8,"if " ++ r.key ++ " in " ++ allowed ++ ":",some s.gate),(12,r.local ++ ".append(" ++ slot ++ ")",some s.access),
        (4,"return " ++ r.local,s.finish)]
    | .write => do
      if s.start.isSome || s.finish.isSome then throw .invalidProgram
      pure [(4,"for " ++ r.key ++ ", " ++ r.local ++ " in " ++ items ++ ":",some s.loop),
        (8,"if " ++ r.key ++ " in " ++ allowed ++ ":",some s.gate),(12,slot ++ " = " ++ r.local,some s.access)]
  let mut text := "def " ++ r.entry ++ "(" ++ String.intercalate ", " r.parameters ++ "):\n"
  if r.entrySite != 4 || r.bodySite != text.utf8ByteSize + 4 then throw .invalidProgram
  for (indent,statement,site) in lines do
    if site != some (text.utf8ByteSize + indent) then throw .invalidProgram
    text := text ++ String.mk (List.replicate indent ' ') ++ statement ++ "\n"
  if text != source then throw .invalidProgram

/-- Reconstruct each permitted access from its operand and iteration. Compare
every selected statement, returned read, namespace value and owning binding. -/
private def Report.replay (r : Report) : Except Error (List String) := do
  if r.members.isEmpty || r.members.length > 8 || !r.members.Nodup || !r.members.all label ||
      r.keys.isEmpty || r.keys.length > 8 || !r.allowed.Nodup then throw .invalidMembers
  if !(r.keys ++ r.allowed ++ r.literal.toList).all r.members.contains then throw .unknownMember
  let initial := (List.range r.members.length).map (· + 1)
  if r.before != initial then throw .wrongStart
  let s := r.sites
  let mut state := initial
  let mut reads := []
  let mut actual := []
  let mut trace := s.start.toList
  for (key,index) in r.keys.zipIdx do
    trace := trace ++ [s.loop,s.gate]
    if r.allowed.contains key then
      let field := r.literal.getD key
      let slot := r.members.idxOf field
      let some value := state[slot]? | throw .unknownMember
      trace := trace ++ [s.access]
      actual := field :: actual
      match r.operation with
      | .read => reads := value :: reads
      | .write => state := state.set slot (index + 101)
  if r.trace != trace ++ [s.loop] ++ s.finish.toList then throw .wrongTrace
  if r.returned != (if r.operation = .read then some reads.reverse else none) then throw .wrongReturn
  if r.namespaceAfter != state then throw .wrongNamespace
  if r.after != (if r.live then state else initial) then throw .wrongOwnerState
  return actual.reverse

structure BindingObservation where
  owner : Owner
  operation : Operation
  live : Bool
  dynamic : Bool
  target : String
  keys : List String
  touched : Bool

structure Observation extends BindingObservation where
  permitted : Bool

def observeBinding (r : Report) (source sr rr : String) (a : BindingReview) : Except Error BindingObservation := do
  (r.toHeader.check "witness-python-namespace-access/1" source sr rr a.toApproval).mapError Error.header
  r.checkProgram source
  if r.sites.access != a.site then throw .differentSite
  if (r.owner,r.live,r.members,r.keys,r.allowed) != (a.owner,a.live,a.members,a.keys,a.allowed) then throw .differentInvocation
  let touched ← r.replay
  if !r.members.contains a.target then throw .unknownMember
  return ⟨r.owner,r.operation,r.live,r.literal.isNone,a.target,r.keys,touched.contains a.target⟩

def observe (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  let binding ← observeBinding r source sr rr a.toBindingReview
  if a.actor.isEmpty then throw .unknownRight
  let rights := a.rights.map (fun right => ((right.actor,right.member,right.operation),right.allowed))
  let permitted ← CheckedInput.lookupUnique .unknownRight .ambiguousRight (a.actor,a.target,r.operation) rights
  return ⟨binding, permitted⟩

def Observation.control (e : Observation) (op : Operation) : AccessControl String where
  inScope member := member = e.target ∧ e.operation = op ∧ e.live = true
  intended member := member = e.target ∧ e.permitted = true
  specified member := member = e.target ∧ e.operation = op ∧ e.touched = true
  effective member := member = e.target ∧ e.operation = op ∧ e.live = true ∧ e.touched = true

def Observation.access (e : Observation) : CodeResourceAccess String := ⟨e.control .read,e.control .write⟩

theorem Observation.denied_iff (e : Observation) (op : Operation) : UnauthorizedAccess (e.control op) e.target ↔
    e.operation = op ∧ e.live = true ∧ e.permitted = false ∧ e.touched = true := by
  simp [UnauthorizedAccess,control]
  constructor
  · rintro ⟨⟨kind,live⟩,denied,_,_,touched⟩
    exact ⟨kind,live,denied,touched⟩
  · rintro ⟨kind,live,denied,touched⟩
    exact ⟨⟨kind,live⟩,denied,kind,live,touched⟩

theorem Observation.unrestricted_iff (e : Observation) : e.access.unrestricted e.target ↔
    e.live = true ∧ e.permitted = false ∧ e.touched = true := by
  change UnauthorizedAccess (e.control .read) e.target ∨ UnauthorizedAccess (e.control .write) e.target ↔ _
  rw [e.denied_iff,e.denied_iff]
  cases h : e.operation <;> simp [h]

end CWE.NamespaceAccess
