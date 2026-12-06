import Vulnology.Theories.Material
import Vulnology.CWE.CodeDownload
import Vulnology.CWE.BrowserComponentTrace
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule

namespace CWE.CodeDownloadSource
open BrowserComponent

structure Report extends BrowserComponent.Report where
  pin : String
  blocked : List String
  deriving Lean.FromJson

structure Review extends Binding where
  remoteDelivery : Option Bool
  originVerified : Option Bool
  otherIntegrityVerified : Option Bool
  releasePin : Option String
  deriving Lean.FromJson

inductive Error where
  | component (cause : BrowserComponent.Error) | wrongDigest | incorrectBlock | unknownDelivery
  | unknownOrigin | unknownIntegrity | unknownRelease
  deriving DecidableEq

structure Evidence where
  trace : Observation
  remote : Bool
  origin : Bool
  integrity : Bool

def Evidence.download (e : Evidence) : CodeDownload String String where
  remote l := l = e.trace.origin ∧ e.remote = true
  fetched l a := l = e.trace.origin ∧ a = e.trace.asset
  kind _ := .source
  executesResponse _ _ := e.trace.realm.isSome = true
  originVerified _ _ := e.origin = true
  integrityVerified _ _ := e.integrity = true

def meaning (e : Evidence) := DownloadOfCodeWithoutIntegrityCheck e.download e.trace.origin e.trace.asset

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if !SourceDigest.isSha256 sr || !SourceDigest.isSha256 rr then throw .wrongDigest
  let pin := if r.pin.isEmpty then none else some r.pin
  let o ← (observe r.toReport source sr rr a.toBinding "witness-script-integrity/1" pin).mapError Error.component
  let blocked := "Failed to find a valid digest in the 'integrity' attribute for resource '" ++ o.asset ++
    "' with computed SHA-256 integrity '" ++ markerDigest ++ "'. The resource has been blocked."
  if r.blocked != (if pin.any (· != markerPin) then [blocked] else []) then throw .incorrectBlock
  let remote ← CheckedInput.require .unknownDelivery a.remoteDelivery
  let origin ← CheckedInput.require .unknownOrigin a.originVerified
  let other ← CheckedInput.require .unknownIntegrity a.otherIntegrityVerified
  let mut verified := other
  if let some token := pin then
    let approved ← CheckedInput.require .unknownRelease a.releasePin
    if !validPin approved then throw .wrongDigest
    verified := verified || (token == approved && token == markerPin)
  return ⟨o,remote,origin,verified⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning := meaning
  decideMeaning e := by unfold meaning DownloadOfCodeWithoutIntegrityCheck Evidence.download; infer_instance

end CWE.CodeDownloadSource
