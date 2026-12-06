import Vulnology.Theories.Material
import Vulnology.CWE.PublicHookArguments
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.Decimal

namespace CWE.HookArguments.Replay

structure Arguments where
  label : String
  countType : String
  countText : String
  deriving Lean.FromJson, BEq

structure Sites where
  guard : Nat
  reject : Nat
  forward : Nat
  install : Nat
  target : Nat
  deriving Lean.FromJson

structure Trial where
  arguments : Arguments
  trace : List Nat
  result : Option String
  forwarded : List Arguments
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  api : String
  installed : Bool
  sites : Sites
  trials : List Trial
  deriving Lean.FromJson

structure Contract where
  labels : List String
  countType : String
  minimum : Nat
  maximum : Nat
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  interpreter : String
  scope : String
  api : String
  userAccessible : Option Bool
  arguments : Option Arguments
  contract : Option Contract
  deriving Lean.FromJson

inductive Error where
  | differentSource | differentReport | differentInterpreter | unobservedDeployment | differentAPI | missingBinding
  | wrongSites | incompleteTrials | invalidForwarding | invalidDecision | unknownTuple | differentTuple
  | unknownAccess | unknownContract | differentContract
  deriving DecidableEq

def checkTrial (sites : Sites) (row : Trial) : Except Error Bool := do
  let a := row.arguments
  let actual ← if row.trace == [sites.guard,sites.reject] then do
      if !row.forwarded.isEmpty || row.result.isSome then throw .invalidForwarding
      pure false
    else if row.trace == [sites.guard,sites.forward,sites.target] then do
      if row.forwarded != [a] || row.result != some (a.label ++ ":" ++ a.countText) then throw .invalidForwarding
      pure true
    else throw .invalidDecision
  let accepts := ["map","leaf"].contains a.label && a.countType == "int" && ["1","2","3"].contains a.countText
  if actual != accepts then throw .invalidDecision
  return actual

def resolve (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  if r.format != "witness-python-public-hook/1" || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.source_sha256 then throw .differentSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .differentReport
  if !SourceDigest.isSha256 r.python_sha256 || r.python_sha256 != a.interpreter then throw .differentInterpreter
  if a.scope != "in-process-gallery-api" then throw .unobservedDeployment
  if a.api != "caption" || r.api != a.api then throw .differentAPI
  if !r.installed then throw .missingBinding
  let s := r.sites
  if !(s.guard < s.reject && s.reject < s.forward && s.forward < s.target && s.target < s.install) ||
      ![(s.guard,"if"),(s.reject,"return"),(s.forward,"return"),(s.target,"original"),(s.install,"api")].all
        (fun (site, name) => SourceByteSpan.identifier source site name) then throw .wrongSites
  let suite : List Arguments := [⟨"map","int","1"⟩,⟨"leaf","int","3"⟩,⟨"map","int","0"⟩,⟨"leaf","int","4"⟩,
    ⟨"other","int","2"⟩,⟨"map","bool","True"⟩,⟨"map","str","2"⟩]
  if r.trials.map Trial.arguments != suite then throw .incompleteTrials
  let tuple ← CheckedInput.require .unknownTuple a.arguments
  let decisions ← r.trials.mapM fun t => do pure (t.arguments, ← checkTrial s t)
  let actual ← CheckedInput.lookupUnique .differentTuple .incompleteTrials tuple decisions
  let access ← CheckedInput.require .unknownAccess a.userAccessible
  let rule ← CheckedInput.require .unknownContract a.contract
  if rule.labels != ["map","leaf"] || rule.countType != "int" || rule.minimum != 1 || rule.maximum != 3 then throw .differentContract
  let valid := rule.labels.contains tuple.label && tuple.countType == rule.countType &&
    ((Decimal.parseNatural tuple.countText.toList).any fun n => rule.minimum ≤ n && n ≤ rule.maximum)
  return ⟨true,access,true,true,true,valid,some actual⟩

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := resolve
  meaning v := ImproperPublicHookArgumentValidation v.context () () ()
  decideMeaning v := decidable_of_iff _ v.checked.symm

end CWE.HookArguments.Replay
