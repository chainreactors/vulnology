import Vulnology.Theories.Material
import Vulnology.CWE.DataOriginItems
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.CheckedAssessment

namespace CWE.CardArchive
open PythonSource.FunctionReceipt

structure Document where
  fields : List Nat
  indexed : List Nat
  deriving Lean.FromJson, DecidableEq

structure Trial where
  joined : Bool
  indexNote : Bool
  documents : List Document
  deriving Lean.FromJson, DecidableEq

structure Receipt extends Header where
  sites : List Nat
  samples : List Nat
  sqliteVersion : String
  trials : List Trial
  deriving Lean.FromJson

structure Supplier where
  parameter : String
  origin : String
  trusted : Option Bool
  deriving Lean.FromJson

structure Review extends Approval where
  sqliteVersion : String
  joined : Bool
  indexNote : Bool
  document : Nat
  origins : List Supplier
  deriving Lean.FromJson

inductive Error where
  | header (detail : PythonSource.FunctionReceipt.Error)
  | invalidSource | differentEngine | ambiguousSamples | incompleteTrials | wrongDeposit (joined indexNote : Bool)
  | unknownDocument | invalidSuppliers | unknownTrust | inconsistentTrust | unknownItem (item : Nat)
  | unknownPrimary | unknownCatalogueUse
  deriving DecidableEq

abbrev Item := DataOrigin.Item Nat (String × Bool)
abbrev trusted (item : Item) := item.origin.2

structure Observed where
  fields : List Item
  indexed : List Item
  parameters : List (String × Nat)

private def Receipt.program (r : Receipt) (source : String) : Bool := Id.run do
  let [a,b,g,i,d] := r.parameters | return false
  let [joint, first, second] := r.sites | return false
  let both := "(" ++ a ++ "," ++ b ++ ")"
  let one := fun s => "(" ++ s ++ ",)"
  let call := fun fields ids => d ++ "(" ++ fields ++ "," ++ ids ++ ")"
  let select := fun yes no => yes ++ "if" ++ i ++ "else" ++ no
  return SourceByteSpan.identifier source r.bodySite "if" && r.sites.all (fun s => SourceByteSpan.identifier source s d) &&
    PythonSource.codeBetween source r.bodySite joint ("if" ++ g ++ ":") &&
    PythonSource.codeBetween source joint first (call both (select both (one a)) ++ "else:") &&
    PythonSource.codeBetween source first second (call (one a) (one a)) &&
    PythonSource.codeToEnd source second (call (one b) (select (one b) "()"))

private def trialDocuments (primary extra : Nat) (joined indexNote : Bool) : List Document :=
  let addition := if indexNote then [extra] else []
  if joined then [⟨[primary, extra], primary :: addition⟩]
  else [⟨[primary], [primary]⟩, ⟨[extra], addition⟩]

def observe (r : Receipt) (source sr rr : String) (a : Review) : Except Error Observed := do
  (r.toHeader.check "witness-python-card-archive/1" source sr rr a.toApproval).mapError Error.header
  if !r.program source then throw .invalidSource
  if r.sqliteVersion.isEmpty || r.sqliteVersion != a.sqliteVersion then throw .differentEngine
  let [x,y] := r.samples | throw .ambiguousSamples
  if x == y then throw .ambiguousSamples
  let choices := [(false,false),(false,true),(true,false),(true,true)]
  if r.trials.map (fun t => (t.joined,t.indexNote)) != choices then throw .incompleteTrials
  for t in r.trials do
    if t.documents != trialDocuments x y t.joined t.indexNote then throw (.wrongDeposit t.joined t.indexNote)
  let t ← CheckedInput.require .incompleteTrials (r.trials.find? fun t => t.joined == a.joined && t.indexNote == a.indexNote)
  let doc ← CheckedInput.require .unknownDocument t.documents[a.document]?
  let [p,q] := a.origins | throw .invalidSuppliers
  let names := r.parameters.take 2
  if [p.parameter,q.parameter] != names || p.origin.isEmpty || q.origin.isEmpty then throw .invalidSuppliers
  let pt ← CheckedInput.require .unknownTrust p.trusted
  let qt ← CheckedInput.require .unknownTrust q.trusted
  if p.origin == q.origin && pt != qt then throw .inconsistentTrust
  let items : List (Nat × Item) := [(x, ⟨x,p.origin,pt⟩), (y, ⟨y,q.origin,qt⟩)]
  let resolve := fun n => CheckedInput.require (.unknownItem n) (items.lookup n)
  return ⟨← doc.fields.mapM resolve, ← doc.indexed.mapM resolve, names.zip [x,y]⟩

/-- Both rule projections consume the same verified occurrence. Each owns its
additional review evidence, predicate and decision procedure. -/
structure Rule (Policy Evidence : Type) where
  selection : Policy → Review
  project : Policy → Observed → Except Error Evidence
  meaning : Evidence → Prop
  decidableMeaning : DecidablePred meaning

variable {Policy Evidence : Type}

def Rule.inspect (rule : Rule Policy Evidence) (r : Receipt) (source sr rr : String) (p : Policy) :=
  (observe r source sr rr (rule.selection p)).bind (rule.project p)

def Rule.assess (rule : Rule Policy Evidence) (r : Receipt) (source sr rr : String) (p : Policy) :=
  (rule.inspect r source sr rr p).map fun e => @decide _ (rule.decidableMeaning e)

theorem Rule.positive_iff (rule : Rule Policy Evidence) (r s sr rr p) : rule.assess r s sr rr p = .ok true ↔
    ∃ e, rule.inspect r s sr rr p = .ok e ∧ rule.meaning e := by
  letI := rule.decidableMeaning
  exact CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem Rule.negative_iff (rule : Rule Policy Evidence) (r s sr rr p) : rule.assess r s sr rr p = .ok false ↔
    ∃ e, rule.inspect r s sr rr p = .ok e ∧ ¬ rule.meaning e := by
  letI := rule.decidableMeaning
  exact CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem Rule.error_iff (rule : Rule Policy Evidence) (r s sr rr p reason) : rule.assess r s sr rr p = .error reason ↔
    rule.inspect r s sr rr p = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.CardArchive
