import Vulnology.Theories.Material
import Vulnology.CWE.CustomSchemeAuthorization
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.PythonSourceSpan
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest

namespace CWE.CustomScheme.Source

structure Registration where
  scheme : String
  handler : String
  installed : Bool
  actors : List String
  delivered : List String
  gate : String
  allowed : List String
  deriving Lean.FromJson

structure Sites where
  route : Nat
  unregistered : Nat
  platform : Nat
  undelivered : Nat
  gate : Nat
  denied : Nat
  invoke : Nat
  deriving Lean.FromJson

structure Trial where
  actor : String
  url : String
  trace : List Nat
  result : List String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  handler : String
  handlerSite : Nat
  registrationRevision : String
  sites : Sites
  trials : List Trial
  deriving Lean.FromJson

structure Materials where
  report : Report
  registration : Registration
  registrationRevision : String

structure Policy where
  scope : SourcePolicy.Scope
  registrationRevision : String
  reportRevision : String
  pythonRevision : String
  scheme : String
  handler : String
  actors : Option (List String)
  intended : Option (List String)
  custom : Option Bool
  deriving Lean.FromJson

inductive Error where
  | source | report | interpreter | registration | differentRoute | invalidProgram
  | unknownActors | unknownPolicy | unknownScheme | incompleteTrials | differentTrace | differentResult
  deriving DecidableEq

private def program (r : Report) (src : String) : Bool := Id.run do
  let s := r.sites
  let code := PythonSource.codeBetween src
  return r.handler == "show_title" && r.entry == "open_url" &&
    [(r.handlerSite,r.handler),(r.entrySite,r.entry),(s.route,"if"),(s.unregistered,"return"),
     (s.platform,"if"),(s.undelivered,"return"),(s.gate,"if"),(s.denied,"return"),(s.invoke,"return")].all
      (fun (i,n) => SourceByteSpan.identifier src i n) &&
    code 0 r.handlerSite "def" && code r.handlerSite r.entrySite "show_title():return\"Paper\"def" &&
    code r.entrySite s.route "open_url(caller,url,registration,split):" &&
    code s.route s.unregistered "ifnotregistration[\"installed\"]orsplit(url).scheme!=registration[\"scheme\"]:" &&
    code s.unregistered s.platform "returnNone" &&
    code s.platform s.undelivered "ifcallernotinregistration[\"delivered\"]:" &&
    code s.undelivered s.gate "returnNone" &&
    code s.gate s.denied "ifregistration[\"gate\"]==\"listed\"andcallernotinregistration[\"allowed\"]:" &&
    code s.denied s.invoke "returnNone" && PythonSource.codeToEnd src s.invoke "returnshow_title()"

private def validActors (names : List String) :=
  names.length ≤ 16 && names.Nodup && names.all (fun n => !n.isEmpty && n.length ≤ 24 &&
    n.toList.all (fun c => 'a' ≤ c && c ≤ 'z'))

private def Registration.valid (g : Registration) : Bool := Id.run do
  let first :: rest := g.scheme.toList | return false
  let lower := fun c => 'a' ≤ c && c ≤ 'z'
  return lower first && rest.length < 32 && rest.all (fun c => lower c || c.isDigit || ['+','-','.'].contains c) &&
    [g.actors,g.delivered,g.allowed].all validActors && (g.delivered ++ g.allowed).all g.actors.contains &&
    (g.gate == "listed" || (g.gate == "open" && g.allowed.isEmpty))

private def expected (r : Report) (g : Registration) (actor : String) (matched : Bool) : List Nat × List String :=
  let s := r.sites
  if !g.installed || !matched then ([s.route,s.unregistered],[])
  else if !g.delivered.contains actor then ([s.route,s.platform,s.undelivered],[])
  else if g.gate == "listed" && !g.allowed.contains actor then ([s.route,s.platform,s.gate,s.denied],[])
  else ([s.route,s.platform,s.gate,s.invoke,r.handlerSite],["Paper"])

structure Evidence where
  custom : Bool
  installed : Bool
  actors : List String
  admitted : List String
  intended : List String

def Evidence.handler (e : Evidence) := population e.custom e.installed e.actors e.admitted e.intended

def inspect (m : Materials) (src sr rr : String) (p : Policy) : Except Error Evidence := do
  let r := m.report
  let g := m.registration
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || p.scope.revision != sr then throw .source
  if r.format != "witness-python-paper-url/1" || !SourceDigest.isSha256 rr || p.reportRevision != rr then throw .report
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 || r.python_sha256 != p.pythonRevision then throw .interpreter
  if !SourceDigest.isSha256 m.registrationRevision || r.registrationRevision != m.registrationRevision ||
      p.registrationRevision != m.registrationRevision || !g.valid then throw .registration
  if r.entry != p.scope.callable || p.scope.language != "python" || g.handler != r.handler ||
      g.handler != p.handler || g.scheme != p.scheme then throw .differentRoute
  if !program r src then throw .invalidProgram
  let actors ← CheckedInput.require .unknownActors p.actors
  let intended ← CheckedInput.require .unknownPolicy p.intended
  let custom ← CheckedInput.require .unknownScheme p.custom
  if actors != g.actors then throw .unknownActors
  if !validActors intended || !intended.all actors.contains then throw .unknownPolicy
  let trials := actors.flatMap (fun actor => [true,false].map fun matched => (actor,matched))
  if r.trials.length != trials.length then throw .incompleteTrials
  let mut admitted := []
  for (t,(actor,matched)) in r.trials.zip trials do
    let scheme := if matched then g.scheme else "unused-" ++ g.scheme
    if t.actor != actor || t.url != scheme ++ "://shelf/title" then throw .incompleteTrials
    let (trace,result) := expected r g actor matched
    if t.trace != trace then throw .differentTrace
    if t.result != result then throw .differentResult
    if matched && !t.result.isEmpty then admitted := actor :: admitted
  return ⟨custom,g.installed,actors,admitted,intended⟩

def rule : SourceInspection.Rule Materials Policy Error Evidence where
  inspect := inspect
  meaning e := ImproperAuthorizationInHandlerForCustomURLScheme e.handler
  decideMeaning e := decidable_of_iff _ (population_iff e.custom e.installed e.actors e.admitted e.intended).symm

end CWE.CustomScheme.Source
