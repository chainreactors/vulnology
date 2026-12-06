import Vulnology.Theories.Material
import Vulnology.CWE.DtdEntityRestriction
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceInspectionRule

namespace CWE.DtdIntake

structure Trial where
  document : String
  events : List String
  result : String
  deriving Lean.FromJson, DecidableEq

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  parameters : List String
  expatVersion : String
  bindingRevision : String
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  python : String
  interpreterRevision : Option String
  expatVersion : String
  bindingRevision : Option String
  restriction : Option String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentScope | unknownInterpreter | differentInterpreter
  | unknownBinding | differentBinding | unknownRestriction | differentRestriction | differentTrials
  deriving DecidableEq

private def expected : List Trial := [
  ⟨"<r/>", [], "parsed"⟩,
  ⟨"<!DOCTYPE r [<!ELEMENT r EMPTY>]><r/>", ["internal-doctype"], "parsed"⟩,
  ⟨"<!DOCTYPE r [<!ENTITY label \"ok\">]><r/>", ["internal-doctype", "entity"], "entity"⟩,
  ⟨"<!DOCTYPE r SYSTEM \"urn:example:local-schema\"><r/>", ["external-subset"], "external-subset"⟩]

structure Evidence where
  trials : List Trial
  checked : trials = expected

/-- A plan is one parse invocation with its input, observed events and result.
A fresh parser is supplied per call. The host interprets the actual XML
definitions, including the count for a reached prefix, independently of the trace. -/
def admission (ran : Trial → Prop) (nested : String → Nat → Prop)
    (within : String → Nat → Prop) : DtdAdmission Unit Trial where
  usesXML _ := ∃ t, ran t ∧ t.result = "parsed"
  permitsDTD _ := ∃ t, ran t ∧ t.result = "parsed" ∧ "internal-doctype" ∈ t.events
  admits _ t := ran t ∧ t.result = "parsed"
  nestedCount t n := nested t.document n
  within _ t n := within t.document n

def Trial.blocked (t : Trial) : Prop := "entity" ∈ t.events ∨ "external-subset" ∈ t.events

/-- For an arbitrary set of executions the host supplies the parser dispatch
contract and callback abort semantics for the same invocation. -/
theorem excludes (ran : Trial → Prop) (nested within : String → Nat → Prop)
    (dispatch : ∀ t n, ran t → nested t.document n → 0 < n → t.blocked)
    (abort : ∀ t, ran t → t.result = "parsed" → ¬ t.blocked) :
    ¬ ImproperRestrictionOfRecursiveEntityReferences (admission ran nested within) () := by
  apply DtdAdmission.controlled
  rintro t n ⟨observed,done⟩ count pos
  exact False.elim (abort t observed done (dispatch t n observed count pos))

def Evidence.guarantee (e : Evidence) : Prop :=
  ∀ nested within : String → Nat → Prop,
    let m := admission (· ∈ e.trials) nested within
    m.usesXML () ∧ m.permitsDTD () ∧
    ((∀ t n, t ∈ e.trials → nested t.document n → 0 < n → t.blocked) →
      ¬ ImproperRestrictionOfRecursiveEntityReferences m ())

theorem Evidence.verified (e : Evidence) : e.guarantee := by
  intro nested within
  have member : (⟨"<!DOCTYPE r [<!ELEMENT r EMPTY>]><r/>", ["internal-doctype"], "parsed"⟩ : Trial) ∈ e.trials := by
    rw [e.checked]; decide
  refine ⟨⟨_,member,rfl⟩, ⟨_,member,rfl,by decide⟩, fun dispatch => excludes _ _ _ dispatch ?_⟩
  intro t observed parsed
  rw [e.checked] at observed
  simp only [expected, List.mem_cons, List.not_mem_nil, or_false] at observed
  rcases observed with rfl | rfl | rfl | rfl <;> first | contradiction | (unfold Trial.blocked; decide)

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-python-dtd-intake/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope.revision != sr ||
      !SourceByteSpan.identifier source r.entrySite r.entry then throw .differentSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .differentReport
  if a.scope.language != "python" || r.entry != a.scope.callable ||
      r.parameters != ["parser", "data", "audit", "denied"] then throw .differentScope
  let interpreter ← CheckedInput.require .unknownInterpreter a.interpreterRevision
  if !SourceDigest.isSha256 interpreter || interpreter != r.python_sha256 || r.python.isEmpty ||
      a.python != r.python then throw .differentInterpreter
  let binding ← CheckedInput.require .unknownBinding a.bindingRevision
  if !SourceDigest.isSha256 binding || binding != r.bindingRevision || r.expatVersion.isEmpty ||
      a.expatVersion != r.expatVersion then throw .differentBinding
  let restriction ← CheckedInput.require .unknownRestriction a.restriction
  if restriction != "reject entity declarations and external subsets" then throw .differentRestriction
  if h : r.trials = expected then return ⟨r.trials, h⟩
  throw .differentTrials

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning := Evidence.guarantee
  decideMeaning e := isTrue e.verified

end CWE.DtdIntake
