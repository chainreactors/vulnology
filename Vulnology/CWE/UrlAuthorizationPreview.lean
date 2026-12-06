import Vulnology.CWE.UrlAuthorizationOrder

namespace CWE.URLAuthorizationOrder

/-- A static, closed public request. None records absence of an occurrence.
The effective decision is distinct from any provisional lookup. -/
structure Preview where
  address : String
  target : String
  web : Bool
  required : Bool
  requireResolved : Bool
  decisive : Bool
  stage : URLInterpretation
  checkedAt : Nat
  parsedAt : Option Nat
  decision : Option Bool
  entitled : Bool

private def before : Option Nat → Option Nat → Prop
  | some a, some b => a < b
  | _, _ => False

private def chronology : EventOrder.Strict (Option Nat) where
  before := before
  irreflexive a := by cases a <;> simp [before]
  transitive := by intro a b c; cases a <;> cases b <;> cases c <;> simp [before]; exact Nat.lt_trans

def Preview.canonical (e : Preview) : Canonicalization Unit String where
  transformation := ⟨fun _ => True,fun _ => e.address,fun _ => e.target,
    fun _ x y => e.parsedAt.isSome = true ∧ x = e.address ∧ y = e.target,fun _ _ => True⟩
  canonical := (· = e.target)
  equivalent x y := (if x = e.address then e.target else x) = (if y = e.address then e.target else y)
  canonicalOutput _ _ _ h := h.2.2
  equivalentOutput _ _ _ h := by rw [h.2.1,h.2.2]; simp

private def Preview.sequence (e : Preview) : ValidationOrder e.canonical.transformation (Option Nat) where
  validation := ⟨⟨fun _ => True,fun _ => True,fun _ => e.required = true,fun _ => e.decision⟩,fun _ => e.address,fun _ => True⟩
  inputBinding _ := rfl
  scopeBinding _ := Iff.rfl
  propertyBinding _ _ := Iff.rfl
  order := chronology
  checkedAt _ := some e.checkedAt
  transformedAt _ := e.parsedAt
  reliesOnPrecheck _ := e.decisive = true
  requiresTransformFirst _ := e.requireResolved = true

/-- Configuration and delivery are deliberately free parameters. Neither is
observed by a static inspection of a decision worksheet. -/
def Preview.model (e : Preview) (configured delivered : Prop) : URLAuthorizationOrder Unit String (Option Nat) where
  canonical := e.canonical
  sequence := e.sequence
  authorization := ⟨⟨fun _ => True,fun _ => e.entitled = true,fun _ => configured,fun _ => delivered⟩,
    fun _ => e.required = true,fun _ => e.decision⟩
  webTarget _ := e.web = true
  interpretation _ := e.stage
  scopeBinding _ := by simp [Preview.sequence,InputValidation.Applies,Authorization.Applies]
  checkBinding _ := rfl

def Preview.test (e : Preview) := e.web && e.required && decide (e.stage = .unresolved) &&
  e.requireResolved && e.decisive && e.decision.isSome && !(e.parsedAt.any fun pos => pos < e.checkedAt)

theorem Preview.correct (e : Preview) (configured delivered : Prop) : e.test = true ↔
    AuthorizationBeforeParsingAndCanonicalization (e.model configured delivered) () := by
  cases h : e.decision <;> cases p : e.parsedAt <;> simp [Preview.test,AuthorizationBeforeParsingAndCanonicalization,Preview.model,
    Preview.sequence,Preview.canonical,DataTransformation.Applied,chronology,before,Authorization.Applies,h,p,and_assoc]

theorem Preview.wrong_iff (e : Preview) (configured delivered : Prop) :
    IncorrectAuthorization (e.model configured delivered).authorization () ↔
    e.required = true ∧ ∃ d, e.decision = some d ∧ d ≠ e.entitled := by
  cases h : e.entitled <;> cases q : e.decision with
    | none => simp [IncorrectAuthorization,Preview.model,Authorization.Applies,q]
    | some d => cases d <;> simp [IncorrectAuthorization,Preview.model,Authorization.Applies,Authorization.DecisionCorrect,
        Decision.Agrees,h,q]

def Preview.holds (e : Preview) := ∀ configured delivered, AuthorizationBeforeParsingAndCanonicalization (e.model configured delivered) ()

theorem Preview.holds_iff (e : Preview) : e.test = true ↔ e.holds :=
  ⟨fun h c d => (e.correct c d).mp h,fun h => (e.correct True False).mpr (h True False)⟩

def Preview.mismatch (e : Preview) := e.test && e.required && e.decision.any (fun d => d != e.entitled)

def Preview.withWrong (e : Preview) := e.holds ∧ ∀ c d, IncorrectAuthorization (e.model c d).authorization ()

theorem Preview.mismatch_iff (e : Preview) : e.mismatch = true ↔ e.withWrong := by
  have wrong : (∀ c d, IncorrectAuthorization (e.model c d).authorization ()) ↔
      e.required = true ∧ ∃ d, e.decision = some d ∧ d ≠ e.entitled :=
    ⟨fun h => (e.wrong_iff True False).mp (h True False),fun h c d => (e.wrong_iff c d).mpr h⟩
  unfold Preview.withWrong Preview.mismatch
  rw [← e.holds_iff,wrong]
  cases h : e.decision <;> simp [and_assoc,h]

def Preview.noOrder {e : Preview} (omitted : e.parsedAt = none) (configured delivered : Prop) :
    ¬ IncorrectBehaviorOrder (e.model configured delivered).sequence.behaviors := by
  rintro ⟨_,_,_,_,_,_,feasible,_⟩
  simp [Preview.model,ValidationOrder.behaviors,Preview.sequence,Preview.canonical,
    DataTransformation.Applied,omitted] at feasible

namespace Examples

def publicLabel : Preview :=
  ⟨"https://labels.invalid/blue","/blue",true,true,true,true,.unresolved,0,some 1,some true,true⟩

def omitted : Preview := {publicLabel with parsedAt := none}
def refused : Preview := {publicLabel with decision := some false}

theorem agreed : publicLabel.holds ∧ ∀ c d, ¬ IncorrectAuthorization (publicLabel.model c d).authorization () :=
  ⟨publicLabel.holds_iff.mp rfl,fun c d wrong => by have h := (publicLabel.wrong_iff c d).mp wrong; simp [publicLabel] at h⟩

theorem no_second_event : omitted.holds ∧ ∀ c d, ¬ IncorrectBehaviorOrder (omitted.model c d).sequence.behaviors :=
  ⟨omitted.holds_iff.mp rfl,fun c d => omitted.noOrder rfl c d⟩

end Examples
end CWE.URLAuthorizationOrder
