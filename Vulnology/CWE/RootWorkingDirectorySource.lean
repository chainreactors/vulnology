import Vulnology.Theories.Material
import Vulnology.CWE.RootWorkingDirectory
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule

namespace CWE.RootWorkingDirectory.C

structure Build where
  compiler : String
  standIns : String
  binary : String
  deriving DecidableEq, Lean.FromJson

structure Call where
  name : String
  declarationSite : Nat
  callSite : Nat
  operandSite : Nat
  failureReturn : Nat
  deriving DecidableEq, Lean.FromJson

structure Input where
  rootStatus : Int
  cwdStatus : Int
  before : Nat
  deriving DecidableEq, Lean.FromJson

structure Path extends Input where
  rootCalls : Nat
  cwdCalls : Nat
  rootAfter : Nat
  finalDirectory : Nat
  returned : Nat
  deriving Lean.FromJson

structure Report extends Build where
  format : String
  source_sha256 : String
  function : String
  functionSite : Nat
  parameterSite : Nat
  calls : List Call
  paths : List Path
  deriving Lean.FromJson

structure Window where
  run : Input
  binary : String
  kind : String
  complete : Option Bool
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  build : Build
  selected : Input
  window : Option Window
  deriving Lean.FromJson

inductive Error where
  | source | report | build | calls | inventory | rootOutcome | cwdOutcome | returned | directory
  | unknownPath | unknownWindow | differentWindow | partialWindow
  deriving DecidableEq

private def inputs : List Input := [⟨-1,0,1⟩,⟨0,-1,1⟩,⟨0,0,1⟩,⟨0,-1,2⟩]

private def Path.trace (p : Path) : Except Error (Trace Nat) := do
  let created := p.rootStatus == 0
  if p.rootCalls != 1 || p.rootAfter != (if created then 2 else 0) then throw .rootOutcome
  if p.cwdCalls != (if created then 1 else 0) then throw .cwdOutcome
  if p.returned != (if !created then 1 else if p.cwdStatus != 0 then 2 else 0) then throw .returned
  let changes := if !created then [] else [if p.cwdStatus == 0 then some p.rootAfter else none]
  let e : Trace Nat := ⟨p.before,if created then some p.rootAfter else none,some changes⟩
  if e.finalDirectory != some p.finalDirectory then throw .directory
  return e

def rule : SourceInspection.Rule Report Review Error (Trace Nat) where
  inspect r src sr rr a := do
    if r.format != "witness-c-root-directory/1" || sr != r.source_sha256 ||
        sr != "fa8e7d9ca37398b795ad8ea26ed69fd2bd608b95f1988fef0d82c9738ef90ed3" ||
        a.scope != ⟨"c",sr,"configure_directory"⟩ then throw .source
    if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .report
    if r.toBuild != a.build || ![r.compiler,r.standIns,r.binary].all SourceDigest.isSha256 then throw .build
    if r.function != "configure_directory" || (r.functionSite,r.parameterSite) != (74,106) ||
        !SourceByteSpan.identifier src r.functionSite r.function || !SourceByteSpan.identifier src r.parameterSite "directory" ||
        r.calls != [⟨"chroot",4,127,134,1⟩,⟨"chdir",39,177,183,2⟩] ||
        !r.calls.all (fun c => SourceByteSpan.identifier src c.declarationSite c.name && SourceByteSpan.identifier src c.callSite c.name) ||
        !SourceByteSpan.identifier src 134 "directory" || (SourceByteSpan.mk 183 186).read src != some "\"/\"" then throw .calls
    if r.paths.map Path.toInput != inputs then throw .inventory
    let traces ← r.paths.mapM Path.trace
    let index ← CheckedInput.require .unknownPath (inputs.findIdx? (· == a.selected))
    let window ← CheckedInput.require .unknownWindow a.window
    if window.run != a.selected || window.binary != r.binary || window.kind != "initializer-return" then throw .differentWindow
    if (← CheckedInput.require .unknownWindow window.complete) != true then throw .partialWindow
    CheckedInput.require .unknownPath traces[index]?
  meaning := CreationOfChrootJailWithoutChangingWorkingDirectory
  decideMeaning _ := inferInstance

end CWE.RootWorkingDirectory.C
