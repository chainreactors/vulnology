import Vulnology.Theories.Material
import Vulnology.CWE.WindowMessages
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput

namespace CWE.WindowMessages.Helper

structure Decision where
  name : String
  message : Nat
  w : Nat
  l : Nat
  acts : Bool
  deriving Lean.FromJson

structure Imports where
  «KERNEL32.dll» : List String
  «USER32.dll» : List String
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  decisionRevision : String
  driverRevision : String
  mingw : String
  mingwRevision : String
  objdump : String
  clang : String
  clangRevision : String
  windowsFlags : List String
  imports : Imports
  decisions : List Decision
  deriving Lean.FromJson

structure Review where
  scope : String
  sourceRevision : String
  decisionRevision : String
  reportRevision : String
  mingwRevision : String
  clangRevision : String
  message : String
  elevated : Option Bool
  privilegedAction : Option Bool
  lowerDeliverable : Option (List String)
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongToolchain | wrongScope | wrongImports | wrongDecisions
  | unknownMessage | unknownElevation | unknownAction | unknownDelivery
  deriving DecidableEq

def messages : List (String × Nat × Nat × Nat) :=
  [("own-timer",275,7,0),("timer-callback",275,7,4198400),("other-timer",275,8,0),("copy-data",74,0,4096),
   ("close",16,0,0),("user-command",1024,1,0),("null",0,0,0)]

def channel : List String := ["CreateWindowExW","DispatchMessageW","GetMessageW","RegisterClassW","SetTimer"]

def filters : List String := ["ChangeWindowMessageFilter","ChangeWindowMessageFilterEx"]

def actsOn (message w l : Nat) : Bool := message == 275 && w == 7 && l == 0

def Decision.reproduced (d : Decision) : Bool := d.acts == actsOn d.message d.w d.l

structure Evidence where
  elevated : Bool
  grants : Bool
  deliverable : Bool

def Evidence.sample (e : Evidence) : Sample := ⟨e.elevated,true,e.grants,e.deliverable,false⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-c-privileged-window/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.sourceRevision || !SourceDigest.isSha256 r.decisionRevision ||
      r.decisionRevision != a.decisionRevision then throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if r.mingwRevision != a.mingwRevision || r.clangRevision != a.clangRevision ||
      ![r.mingwRevision,r.clangRevision,r.driverRevision].all SourceDigest.isSha256 ||
      r.windowsFlags != ["-municode","-mwindows","-O2","-Wall","-Werror"] then throw .wrongToolchain
  if a.scope != "elevated-message-only-window" then throw .wrongScope
  let user := r.imports.«USER32.dll»
  if !channel.all user.contains || (user ++ r.imports.«KERNEL32.dll»).any filters.contains then throw .wrongImports
  if r.decisions.map (fun d => (d.name,d.message,d.w,d.l)) != messages || !r.decisions.all Decision.reproduced then
    throw .wrongDecisions
  let d ← match r.decisions.find? (·.name == a.message) with
    | some d => pure d
    | none => throw .unknownMessage
  let deliverable ← CheckedInput.require .unknownDelivery a.lowerDeliverable
  return ⟨← CheckedInput.require .unknownElevation a.elevated,d.acts && (← CheckedInput.require .unknownAction a.privilegedAction),
    deliverable.contains d.name⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.sample.finding
  decideMeaning _ := inferInstance

end CWE.WindowMessages.Helper
