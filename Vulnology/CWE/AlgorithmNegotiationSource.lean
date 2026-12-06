import Vulnology.Theories.Material
import Vulnology.Mod.AlgorithmNegotiation
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.AlgorithmNegotiation.Python
open PythonSource.FunctionReceipt

structure Vector where
  suite : Suite
  tag : String
  deriving Lean.FromJson, DecidableEq

structure Plan where
  name : String
  left : List Suite
  right : List Suite
  start : Bool
  acknowledge : Bool
  publish : Bool
  deriving Lean.FromJson, DecidableEq

structure Trial extends Plan where
  offered : List Suite
  proposed : Option Suite
  agreed : Option Suite
  tag : Option String
  deriving Lean.FromJson

structure Report extends Header where
  initiator : String
  responder : String
  mechanism : String
  vectors : List Vector
  trials : List Trial
  deriving Lean.FromJson

structure Context where
  run : String
  initiator : String
  responder : String
  mechanism : String
  deriving Lean.FromJson, DecidableEq

structure Goal extends Context where
  identifier : String
  protection : Option Bool
  deriving Lean.FromJson

structure Comparison extends Context where
  goal : String
  order : Option Order
  deriving Lean.FromJson

structure Review extends Approval where
  selected : Context
  goal : Option Goal
  comparison : Option Comparison
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | source | peers | mechanism | vectors | inventory
  | offer | localChoice | agreement | recordTag | unknownRun | missingGoal | differentGoal | unknownProtection
  | missingComparison | differentComparison | unknownOrder
  deriving DecidableEq

private def both := [Suite.sha256,.sha512]
private def plans : List Plan :=
  [⟨"short-first",both,both,true,true,true⟩,⟨"long-first",both,both.reverse,true,true,true⟩,
   ⟨"left-short",[.sha256],both.reverse,true,true,true⟩,⟨"right-short",both,[.sha256],true,true,true⟩,
   ⟨"disjoint",[.sha256],[.sha512],true,true,true⟩,⟨"idle",both,both,false,false,false⟩,
   ⟨"agreement-only",both,both,true,true,false⟩,⟨"local-choice",both,both,true,false,false⟩]

private def publicTag : Suite → String
  | .sha256 => "cca1646b0820e2ef2fb3e3156f074ab8a38b2d86c2181b24f99873c368e82af1"
  | .sha512 => "57c477a802a2f3ce6934695b80439bc465116c21f91ba923684994d6507d3e636252f989293f5762148fdc1273ed233cf8c450d250ac7392f02259617585501c"

private def Trial.check (t : Trial) : Except Error Unit := do
  if t.offered != (if t.start then t.left else []) then throw .offer
  if t.proposed != t.right.find? t.offered.contains then throw .localChoice
  if t.agreed != (if t.acknowledge then t.proposed else none) then throw .agreement
  if t.tag != (if t.publish then t.agreed.map publicTag else none) then throw .recordTag

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  (r.toHeader.check "witness-python-card-agreement/1" source sr rr a.toApproval).mapError .header
  if !r.toHeader.matchesStatements source ["offered","enabled"] [
      (some r.bodySite,"    ","for suite in enabled:"),(none,"        ","if suite in offered:"),
      (none,"            ","return suite"),(none,"    ","return None")] then throw .source
  if r.initiator != "sender" || r.responder != "reader" ||
      a.selected.initiator != r.initiator || a.selected.responder != r.responder then throw .peers
  if r.mechanism != "card-record-hmac" || a.selected.mechanism != r.mechanism then throw .mechanism
  if !r.vectors.all (fun v => v.tag.length == 2 * v.suite.tagBytes) || r.vectors != [⟨.sha256,"b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"⟩,
      ⟨.sha512,"87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cdedaa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854"⟩] then throw .vectors
  if r.trials.map Trial.toPlan != plans then throw .inventory
  r.trials.forM Trial.check
  let t ← CheckedInput.require .unknownRun (r.trials.find? (fun v => v.name == a.selected.run))
  let g ← CheckedInput.require .missingGoal a.goal
  if g.toContext != a.selected || g.identifier != "card-authentication" then throw .differentGoal
  let protective ← CheckedInput.require .unknownProtection g.protection
  let q ← CheckedInput.require .missingComparison a.comparison
  if q.toContext != a.selected || q.goal != g.identifier then throw .differentComparison
  let order ← CheckedInput.require .unknownOrder q.order
  return ⟨protective,t.left,t.right,t.agreed,order⟩

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning := Observation.finding
  decideMeaning _ := inferInstance

end CWE.AlgorithmNegotiation.Python
