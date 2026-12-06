import Vulnology.Theories.Material
import Vulnology.CWE.HiddenFunctionality
import Vulnology.Theories.TextOccurrence
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput

namespace CWE.HiddenFunctionality.Notes

structure Request where
  user : String
  token : String
  action : String
  note : String
  text : Option String := none
  deriving Lean.FromJson

structure Call where
  name : String
  args : List String
  deriving Lean.FromJson, DecidableEq

structure Trial where
  request : Request
  calls : List Call
  result : String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  parameters : List String
  entrySite : Nat
  bodySite : Nat
  inventory : List String
  trials : List Trial
  deriving Lean.FromJson

structure Credential where
  user : String
  token : String
  deriving Lean.FromJson, DecidableEq

structure Behaviors where
  documented : List String
  specified : List String
  obvious : List String
  violating : List String
  spreading : List String
  personal : List String
  otherResources : List String
  approved : List String
  malicious : List String
  deriving Lean.FromJson

structure Review where
  scope : String
  sourceRevision : String
  reportRevision : String
  credentials : Option (List Credential)
  behaviors : Option Behaviors
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongScope | wrongSite | wrongInventory | wrongTrials | unknownCredentials | unknownBehaviors
  deriving DecidableEq

def requests : List (String × String × String) :=
  [("ana","tok-ana","read"),("ana","tok-ana","write"),("ana","tok-ben","read"),("ana","letmein","read"),
   ("root","","debug"),("ben","tok-ben","export")]

def access : String := "access-without-credential"

def Trial.checked (inventory : List String) (t : Trial) : Bool :=
  t.calls.all (fun c => inventory.contains c.name) &&
    t.calls.head? == some ⟨"session_token",[t.request.user]⟩

def Trial.bypasses (credentials : List Credential) (t : Trial) : Bool :=
  !credentials.contains ⟨t.request.user,t.request.token⟩ &&
    t.calls.any fun c => c.name == "read_note" || c.name == "write_note"

private def reads (source : String) (site : Nat) (text : String) : Bool :=
  SourceByteSpan.read ⟨site,site + text.utf8ByteSize⟩ source == some text

structure Evidence where
  inventory : List String
  bypassed : Bool
  behaviors : Behaviors

def Evidence.catalog (e : Evidence) : Catalog :=
  let b := e.behaviors
  ⟨e.inventory ++ (if e.bypassed then [access] else []),b.documented,b.specified,b.obvious,b.violating,b.spreading,
   [access],[access],b.personal,b.otherResources,b.approved,b.malicious⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-python-notes-service/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.source_sha256 || !SourceDigest.isSha256 r.python_sha256 ||
      r.entry != "serve_note" || r.parameters != ["request","effects"] then throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if a.scope != "closed-effect-notes-service" then throw .wrongScope
  if !(reads source r.entrySite "serve_note(request, effects):" &&
      reads source r.bodySite "if request[\"token\"] != effects.session_token(request[\"user\"]):") then
    throw .wrongSite
  if r.inventory.isEmpty || r.inventory.eraseDups != r.inventory ||
      !r.inventory.all (fun name => TextOccurrence.occurs ("effects." ++ name ++ "(").toList source.toList) then
    throw .wrongInventory
  if r.trials.map (fun t => (t.request.user,t.request.token,t.request.action)) != requests ||
      !r.trials.all (Trial.checked r.inventory) then throw .wrongTrials
  let credentials ← CheckedInput.require .unknownCredentials a.credentials
  return ⟨r.inventory,r.trials.any (Trial.bypasses credentials),← CheckedInput.require .unknownBehaviors a.behaviors⟩

def assessed (meaning : Catalog → Prop) [∀ c, Decidable (meaning c)] : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := meaning e.catalog
  decideMeaning _ := inferInstance

def hidden := assessed fun c => HiddenFunctionality c.model ()
def malicious := assessed Catalog.embeddedMalicious
def trojan := assessed fun c => TrojanHorse c.model ()
def nonReplicating := assessed fun c => NonReplicatingMaliciousCode c.model ()
def replicating := assessed fun c => ReplicatingMaliciousCode c.model ()
def trapdoor := assessed fun c => Trapdoor c.model ()
def spyware := assessed fun c => Spyware c.model ()

end CWE.HiddenFunctionality.Notes
