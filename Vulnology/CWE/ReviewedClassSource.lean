import Vulnology.Theories.Material
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedAssessment

namespace CWE.ReviewedClassSource

variable {E M : Type}

structure Decl (Entry : Type) where
  declaration : SourceByteSpan
  name : String
  site : Nat
  entries : List Entry
  deriving Lean.FromJson

structure Report (Entry : Type) where
  format : String
  language : String
  source_sha256 : String
  classes : List (Decl Entry)
  deriving Lean.FromJson

/-- An independent review identifies the selected class and the complete
inventory of relevant sites in the approved Clang report. -/
structure Review where
  sourceRevision : String
  reportRevision : String
  className : String
  sites : List Nat
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingReview | differentSource | differentReport | unknownClass
  | invalidDeclaration | incompleteInventory | invalidEntry (site : Nat)
  deriving DecidableEq

structure Rule (Entry Model : Type) where
  format : String
  entrySite : Entry → Nat
  read : String → Decl Entry → Except Error Model
  meaning : Model → Prop
  decidableMeaning : DecidablePred meaning

def Decl.binds (decl : Decl E) (source : String) (site : Nat) (name : String) : Bool :=
  decl.declaration.containsSite site && SourceByteSpan.identifier source site name

def compactText (span : SourceByteSpan) (source : String) : Option String :=
  (span.read source).map fun s => String.mk (s.toList.filter fun ch => !ch.isWhitespace)

def Rule.inspect (rule : Rule E M) (r : Report E) (source sr rr : String) (review : Option Review) :
    Except Error M := do
  if r.format != rule.format || r.language != "cpp" then throw .wrongFormat
  let a ← CheckedInput.require .missingReview review
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !(r.classes.map (·.name)).Nodup || !(r.classes.map (·.site)).Nodup ||
      !r.classes.all (fun c => c.declaration.end_byte ≤ source.utf8ByteSize && c.binds source c.site c.name) then
    throw .invalidDeclaration
  let c ← CheckedInput.require .unknownClass (r.classes.find? (·.name == a.className))
  let sites := c.entries.map rule.entrySite
  if !sites.Nodup || sites != a.sites then throw .incompleteInventory
  rule.read source c

def Rule.assess (rule : Rule E M) (r : Report E) (source sr rr : String) (review : Option Review) :=
  (rule.inspect r source sr rr review).map fun e => @decide _ (rule.decidableMeaning e)

theorem Rule.positive_iff (rule : Rule E M) (r source sr rr a) : rule.assess r source sr rr a = .ok true ↔
    ∃ e, rule.inspect r source sr rr a = .ok e ∧ rule.meaning e := by
  letI := rule.decidableMeaning
  exact CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem Rule.negative_iff (rule : Rule E M) (r source sr rr a) : rule.assess r source sr rr a = .ok false ↔
    ∃ e, rule.inspect r source sr rr a = .ok e ∧ ¬ rule.meaning e := by
  letI := rule.decidableMeaning
  exact CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem Rule.error_iff (rule : Rule E M) (r source sr rr a reason) : rule.assess r source sr rr a = .error reason ↔
    rule.inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.ReviewedClassSource
