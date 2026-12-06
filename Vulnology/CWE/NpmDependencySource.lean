import Vulnology.Theories.Material
import Vulnology.CWE.VulnerableDependency
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.Decimal
import Vulnology.Theories.SourceTextFields
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourcePolicy

namespace CWE.VulnerableDependency.Npm

/-- Only canonical stable major.minor.patch releases are in this adapter's
reviewed domain. The semantic model allows any ecosystem-specific ordering. -/
structure Stable where
  major : Nat
  minor : Nat
  patch : Nat
  deriving DecidableEq, Repr

private def coordinate (chars : List Char) : Option Nat :=
  if chars.length > 8 || (chars.head? == some '0' && chars.length > 1) then none
  else Decimal.parseNatural chars

def Stable.read (s : String) : Option Stable := do
  let [a,b,c] := SourceTextFields.split (· == '.') s.toList | none
  return ⟨← coordinate a, ← coordinate b, ← coordinate c⟩

def Stable.before (a b : Stable) : Bool :=
  a.major < b.major || (a.major == b.major && (a.minor < b.minor || (a.minor == b.minor && a.patch < b.patch)))

def inInterval (start stop actual : Stable) : Bool := !actual.before start && actual.before stop

theorem interval_boundaries :
    inInterval ⟨7,0,0⟩ ⟨7,0,5⟩ ⟨7,0,0⟩ = true ∧ inInterval ⟨7,0,0⟩ ⟨7,0,5⟩ ⟨7,0,5⟩ = false := by decide

structure AdvisoryRecord where
  id : String
  source : String
  ecosystem : String
  name : String
  reviewDate : Nat
  status : String
  context : String
  reviewedMajor : Nat
  introduced : String
  fixed : String
  deriving Lean.FromJson

structure Manifest where
  name : String
  version : String
  dependencies : Lean.Json
  deriving Lean.FromJson

structure Lock where
  name : String
  version : String
  lockfileVersion : Nat
  packages : Lean.Json
  deriving Lean.FromJson

structure Distribution where
  name : String
  version : String
  distribution : String
  integrity : String
  sha512 : String
  children : List String
  path : List String
  deriving Lean.FromJson

def Distribution.ref (d : Distribution) := d.name ++ "@" ++ d.version

structure Report where
  format : String
  sourceRevision : String
  manifestRevision : String
  root : String
  npmVersion : String
  resolver : List String
  components : List Distribution
  deriving Lean.FromJson

structure Approval where
  scope : SourcePolicy.Scope
  reportRevision : String
  manifestRevision : String
  advisoryRevision : String
  npmVersion : String
  resolver : List String
  selected : String
  path : List String
  sha512 : String
  thirdParty : Option Bool
  context : Option String
  reviewDate : Nat
  deriving Lean.FromJson

structure Material where
  lock : Lock
  manifest : Manifest
  report : Report
  advisory : AdvisoryRecord
  manifestRevision : String
  advisoryRevision : String

structure Selection where
  dependency : Distribution
  release : Stable
  thirdParty : Bool
  context : String
  asOf : Nat
  advisory : AdvisoryRecord
  introduced : Stable
  fixed : Stable

def Selection.model (s : Selection) : Review Unit (String × Stable) String where
  use := ⟨(), (s.dependency.name, s.release), True⟩
  thirdParty _ := s.thirdParty
  context := s.context
  asOf := s.asOf
  findings := [⟨fun date => s.advisory.reviewDate == date && s.advisory.status == "known",
    fun build ctx => build.1 == s.advisory.name && ctx == s.advisory.context &&
      inInterval s.introduced s.fixed build.2⟩]

inductive Error where
  | differentSource | differentManifest | differentReport | differentToolchain | wrongScope
  | unknownDependency | differentPath | differentDistribution | unknownSupplier
  | differentAdvisory | staleReview | unknownContext | differentContext | unsupportedRelease | outsideReviewedLine
  deriving DecidableEq

private def obj (j : Lean.Json) (k : String) := (j.getObjVal? k).toOption
private def str (j : Lean.Json) (k : String) : Option String := (obj j k).bind fun v => v.getStr?.toOption

private def entry (l : Lock) (d : Distribution) := obj l.packages ("node_modules/" ++ d.name)

private def recorded (l : Lock) (d : Distribution) : Bool :=
  (entry l d).any fun j => str j "version" == some d.version && str j "integrity" == some d.integrity &&
    str j "resolved" == some d.distribution && d.distribution ==
      "https://registry.npmjs.org/" ++ d.name ++ "/-/" ++ d.name ++ "-" ++ d.version ++ ".tgz"

private def edge (m : Material) (parent child : String) : Bool := Id.run do
  let some next := m.report.components.find? (fun d => d.ref == child) | return false
  if !recorded m.lock next then return false
  if parent == m.report.root then
    let some spec := str m.manifest.dependencies next.name | return false
    let locked := (obj m.lock.packages "").bind fun j => obj j "dependencies"
    return (locked.bind fun j => str j next.name) == some spec
  let some prior := m.report.components.find? (fun d => d.ref == parent) | return false
  let deps := (entry m.lock prior).bind fun j => obj j "dependencies"
  return prior.children.contains next.name && (deps.bind fun j => str j next.name).isSome

def inspect (m : Material) (_source sr rr : String) (p : Approval) : Except Error Selection := do
  let r := m.report
  if !SourceDigest.isSha256 sr || sr != p.scope.revision || r.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || rr != p.reportRevision || r.format != "witness-npm-virtual-dependencies/1" then
    throw .differentReport
  if p.scope.language != "npm-lock-v3" || m.lock.lockfileVersion != 3 || p.scope.callable != r.root ||
      r.root != m.lock.name ++ "@" ++ m.lock.version then throw .wrongScope
  let mr := m.manifestRevision
  if !SourceDigest.isSha256 mr || mr != r.manifestRevision || mr != p.manifestRevision || m.lock.name != m.manifest.name ||
      m.lock.version != m.manifest.version then throw .differentManifest
  if r.resolver.length != 5 || !r.resolver.all SourceDigest.isSha256 || r.resolver != p.resolver ||
      r.npmVersion.isEmpty || r.npmVersion != p.npmVersion then throw .differentToolchain
  if !(r.components.map Distribution.ref).Nodup then throw .unknownDependency
  let d ← CheckedInput.require .unknownDependency (r.components.find? fun d => d.ref == p.selected)
  if !recorded m.lock d || d.sha512.length != 128 || d.sha512 != p.sha512 then throw .differentDistribution
  if d.path != p.path || d.path.length < 2 || d.path.head? != some r.root || d.path.getLast? != some d.ref ||
      !d.path.Nodup || !(d.path.zip d.path.tail).all (fun (u,v) => edge m u v) then throw .differentPath
  let third ← CheckedInput.require .unknownSupplier p.thirdParty
  let ctx ← CheckedInput.require .unknownContext p.context
  let a := m.advisory
  if !SourceDigest.isSha256 m.advisoryRevision || m.advisoryRevision != p.advisoryRevision ||
      a.id != "GHSA-3xgq-45jj-v275" || a.source != "https://github.com/advisories/" ++ a.id ||
      a.ecosystem != "npm" || a.name != "cross-spawn" || a.status != "known" then throw .differentAdvisory
  if a.reviewDate != p.reviewDate then throw .staleReview
  if ctx != "published-npm-distribution" || a.context != ctx then throw .differentContext
  let parse := fun v => CheckedInput.require .unsupportedRelease (Stable.read v)
  let actual ← parse d.version
  let start ← parse a.introduced
  let stop ← parse a.fixed
  if !start.before stop || start.major != a.reviewedMajor || stop.major != a.reviewedMajor then throw .differentAdvisory
  if d.name == a.name && actual.major != a.reviewedMajor then throw .outsideReviewedLine
  return ⟨d,actual,third,ctx,p.reviewDate,a,start,stop⟩

def rule : SourceInspection.Rule Material Approval Error Selection where
  inspect := inspect
  meaning s := DependencyOnVulnerableThirdPartyComponent s.model
  decideMeaning s := by
    letI : Decidable s.model.use.included := isTrue trivial
    exact inferInstance

end CWE.VulnerableDependency.Npm
