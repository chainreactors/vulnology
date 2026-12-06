import Vulnology.Theories.Material
import Vulnology.Theories.PythonFunctionReceipt

namespace CWE.ChannelPeers

open PythonSource.FunctionReceipt

structure Trial where
  choice : Bool
  sent : List Nat
  count : Nat
  receiver : String
  received : List Nat
  deriving Lean.FromJson

structure Report extends Header where
  sendSite : Nat
  target : String
  whenTrue : String
  whenFalse : String
  trueSite : Nat
  flagSite : Nat
  falseSite : Nat
  transport : String
  trials : List Trial
  deriving Lean.FromJson

inductive Error where
  | header (why : PythonSource.FunctionReceipt.Error) | unknownPurpose | unknownPeers | invalidPeerInventory
  | invalidSource | unknownTransport | incompleteTrials | wrongDelivery (choice : Bool)
  deriving DecidableEq

structure ObservedDeliveries where
  first : String
  second : String
  off : Trial
  on : Trial

private def Trial.checkDelivery (t : Trial) (choice : Bool) (receiver : String) : Except Error Unit := do
  let sample := [if choice then 8 else 7]
  if t.choice != choice || t.sent != sample || t.count != 1 || t.received != sample || t.receiver != receiver then
    throw (.wrongDelivery choice)
  return ()

def Report.deliveries (r : Report) (format transport source sr rr : String) (approval : Approval) :
    Except Error ObservedDeliveries := do
  (r.toHeader.check format source sr rr approval).mapError Error.header
  let [first, second, flag, msg] := r.parameters | throw .invalidSource
  let names := [first, second]
  if !names.contains r.whenTrue || !names.contains r.whenFalse || r.parameters.contains r.target ||
      !SourceByteSpan.identifier source r.bodySite r.target || !SourceByteSpan.identifier source r.sendSite "return" ||
      !SourceByteSpan.identifier source r.trueSite r.whenTrue || !SourceByteSpan.identifier source r.flagSite flag ||
      !SourceByteSpan.identifier source r.falseSite r.whenFalse ||
      !PythonSource.codeBetween source r.bodySite r.trueSite (r.target ++ "=") ||
      !PythonSource.codeBetween source r.trueSite r.flagSite (r.whenTrue ++ "if") ||
      !PythonSource.codeBetween source r.flagSite r.falseSite (flag ++ "else") ||
      !PythonSource.codeBetween source r.falseSite r.sendSite r.whenFalse ||
      !PythonSource.codeToEnd source r.sendSite ("return" ++ r.target ++ ".send(" ++ msg ++ ")") then throw .invalidSource
  if r.transport != transport then throw .unknownTransport
  let [off,on] := r.trials | throw .incompleteTrials
  off.checkDelivery false r.whenFalse
  on.checkDelivery true r.whenTrue
  return ⟨first, second, off, on⟩

end CWE.ChannelPeers
