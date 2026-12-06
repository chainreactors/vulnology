import Vulnology.Theories.Material
import Vulnology.CWE.UmaskArgument
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule

namespace CWE.UmaskArgument.C
open TemporaryPermissions

structure Input where
  apply : Bool
  supplied : Nat
  requested : Nat
  create : Bool
  deriving Lean.FromJson, BEq

structure Trial extends Input where
  baseline : Nat
  previous : Option Nat
  current : Nat
  effective : Option Nat
  restored : Bool
  deriving Lean.FromJson

structure Build where
  clang : String
  driver : String
  binary : String
  deriving Lean.FromJson, BEq

structure Report extends Build where
  format : String
  source_sha256 : String
  function : String
  functionSite : Nat
  callee : String
  callSite : Nat
  operand : String
  operandSite : Nat
  trials : List Trial
  deriving Lean.FromJson

structure Occurrence extends Input where
  revision : String
  callSite : Nat
  binary : String
  deriving Lean.FromJson, BEq

structure Intent extends Occurrence where
  meaning : Option Meaning
  deriving Lean.FromJson

inductive Scope where | processMask | creationMode
  deriving Lean.FromJson

structure Policy extends Occurrence where
  scope : Scope
  target : Option Nat
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  build : Build
  selected : Input
  intent : Option Intent
  policy : Option Policy
  deriving Lean.FromJson

inductive Error where
  | format | source | report | build | call | inventory | priorMask | activeMask | restoration
  | missingFileMode | differentFileMode | unexpectedFile | unknownTrial | missingIntent | differentIntent
  | unknownMeaning | missingPolicy | differentPolicy | unknownTarget | unobtainableTarget | mode (reason : ModeError)
  deriving DecidableEq

private def mode (bits : Nat) : Except Error Mode :=
  (Mode.fromOctalDigits (bits / 64) (bits / 8 % 8) (bits % 8)).mapError Error.mode

private def trials : List Input :=
  [⟨true,256,256,true⟩,⟨true,255,256,true⟩,⟨true,256,0,true⟩,
   ⟨true,256,256,false⟩,⟨false,256,256,true⟩,⟨true,63,256,true⟩]

private def Trial.check (t : Trial) : Except Error Unit := do
  if t.baseline != 63 || t.previous != (if t.apply then some t.baseline else none) then throw .priorMask
  if t.current != (if t.apply then t.supplied else t.baseline) then throw .activeMask
  if !t.restored then throw .restoration
  if t.create then
    let requested ← mode t.requested
    let mask ← mode t.current
    let observed ← CheckedInput.require .missingFileMode t.effective
    if requested.masked mask != (← mode observed) then throw .differentFileMode
  else if t.effective.isSome then throw .unexpectedFile

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  if r.format != "witness-posix-card-mask/1" then throw .format
  if sr != "b09cc331b4e35369caa6dcf726ef7d4dad7669cb4a45d7e42481bc5aba05296b" ||
      r.source_sha256 != sr || a.scope != ⟨"c",sr,"card_mask"⟩ then throw .source
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .report
  if r.toBuild != a.build || ![r.clang,r.driver,r.binary].all SourceDigest.isSha256 then throw .build
  if (r.function,r.functionSite,r.callee,r.callSite,r.operand,r.operandSite) != ("card_mask",30,"umask",92,"supplied",98) ||
      !SourceByteSpan.identifier source r.functionSite r.function || !SourceByteSpan.identifier source r.callSite r.callee ||
      !SourceByteSpan.identifier source r.operandSite r.operand then throw .call
  if r.trials.map Trial.toInput != trials then throw .inventory
  r.trials.forM Trial.check
  let t ← CheckedInput.require .unknownTrial (r.trials.find? (fun x => x.toInput == a.selected))
  let occurrence : Occurrence := ⟨t.toInput,sr,r.callSite,r.binary⟩
  let intent ← CheckedInput.require .missingIntent a.intent
  if intent.toOccurrence != occurrence then throw .differentIntent
  let specified ← CheckedInput.require .unknownMeaning intent.meaning
  let p ← CheckedInput.require .missingPolicy a.policy
  if p.toOccurrence != occurrence then throw .differentPolicy
  let target ← CheckedInput.require .unknownTarget p.target
  let expected ← mode target
  let contract ← match p.scope with
    | .processMask => pure (Contract.processMask expected)
    | .creationMode => do
      if target &&& t.requested != target then throw .unobtainableTarget
      pure (Contract.creationMode (← mode t.requested) expected)
  return ⟨t.apply, ← mode t.supplied, specified, contract⟩

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning e := UseOfUmaskWithChmodStyleArgument e.model ()
  decideMeaning _ := inferInstance

end CWE.UmaskArgument.C
