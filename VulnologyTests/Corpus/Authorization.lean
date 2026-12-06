import VulnologyTests.Assert

/-! Native Lean 4 synthetic authorization corpus tests. -/
/- Optional synthetic profile. Identifiers stand for host-bound content digests;
   this model does not authenticate files, identities, policies or HTTP traffic. -/
namespace Authorization

structure Scope where
  target : Nat
  revision : Nat
  policy : Nat
  deriving DecidableEq

structure Request where
  scope : Scope
  requestId : Nat
  principal : Nat
  object : Nat
  deriving DecidableEq

structure Delivery where
  scope : Scope
  requestId : Nat
  principal : Nat
  object : Nat
  protectedDigest : Nat
  deliveredDigest : Nat
  status : Nat
  deriving DecidableEq

abbrev Correlated (approved : Scope) (request : Request) (delivery : Delivery) : Prop :=
  request.scope = approved ∧ delivery.scope = approved ∧
  request.requestId = delivery.requestId ∧ request.principal = delivery.principal ∧
  request.object = delivery.object

abbrev ProtectedContentDisclosed (expectedDigest : Nat) (delivery : Delivery) : Prop :=
  expectedDigest ≠ 0 ∧ delivery.protectedDigest = expectedDigest ∧
  delivery.deliveredDigest = expectedDigest

abbrev Violation (approved : Scope) (allows : Nat → Nat → Bool)
    (expectedDigest : Nat) (request : Request) (delivery : Delivery) : Prop :=
  Correlated approved request delivery ∧
  allows request.principal request.object = false ∧
  ProtectedContentDisclosed expectedDigest delivery

/- A concrete witness establishes existence; a failed attempt cannot establish
   the universal negation of this predicate. -/
def ExistsViolation (approved : Scope) (allows : Nat → Nat → Bool)
    (expectedDigest : Nat) : Prop :=
  ∃ request delivery, Violation approved allows expectedDigest request delivery

theorem witness {approved : Scope} {allows : Nat → Nat → Bool}
    {expectedDigest : Nat} {request : Request} {delivery : Delivery}
    (linked : Correlated approved request delivery)
    (denied : allows request.principal request.object = false)
    (disclosed : ProtectedContentDisclosed expectedDigest delivery) :
    ExistsViolation approved allows expectedDigest :=
  ⟨request, delivery, linked, denied, disclosed⟩

def scope : Scope := ⟨10, 42, 3⟩
def allows (principal object : Nat) : Bool := principal == object
def request : Request := ⟨scope, 91, 7, 8⟩
def delivery : Delivery := ⟨scope, 91, 7, 8, 12345, 12345, 200⟩

theorem synthetic_witness : Violation scope allows 12345 request delivery := by
  decide

/- HTTP 200 alone permits a denial message and reveals no protected content. -/
def denialPage : Delivery := { delivery with deliveredDigest := 999 }
theorem status_is_insufficient :
    denialPage.status = 200 ∧ ¬ Violation scope allows 12345 request denialPage := by
  decide

/- A different object/identity/version does not satisfy this approved claim. -/
def otherObject : Delivery := { delivery with object := 9 }
def otherPrincipal : Delivery := { delivery with principal := 8 }
def otherRevision : Delivery := { delivery with scope := ⟨10, 43, 3⟩ }
def otherPolicy : Scope := ⟨10, 42, 4⟩

theorem mismatched_object : ¬ Violation scope allows 12345 request otherObject := by decide
theorem mismatched_principal : ¬ Violation scope allows 12345 request otherPrincipal := by decide
theorem mismatched_revision : ¬ Violation scope allows 12345 request otherRevision := by decide
theorem mismatched_policy : ¬ Violation otherPolicy allows 12345 request delivery := by decide

def authorizedRequest : Request := { request with principal := 8 }
def authorizedDelivery : Delivery := { delivery with principal := 8 }
theorem allowed_access_is_not_a_violation :
    ¬ Violation scope allows 12345 authorizedRequest authorizedDelivery := by decide

end Authorization

namespace VulnologyTests.Corpus.Authorization

theorem check_authorization : (
Authorization.ExistsViolation Authorization.scope Authorization.allows 12345
) :=
by exact ⟨Authorization.request, Authorization.delivery, Authorization.synthetic_witness⟩

theorem check_http200_insufficient : (
Authorization.denialPage.status = 200 ∧ ¬ Authorization.Violation Authorization.scope Authorization.allows 12345 Authorization.request Authorization.denialPage
) :=
Authorization.status_is_insufficient

expect_proof_error
example : (
Authorization.Violation Authorization.scope Authorization.allows 12345 Authorization.request Authorization.denialPage
) :=
by decide

end VulnologyTests.Corpus.Authorization
