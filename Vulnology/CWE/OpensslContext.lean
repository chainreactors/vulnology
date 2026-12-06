import Vulnology.CWE.CWE666ResourcePhase
import Vulnology.CWE.AuthenticationModel

namespace CWE.OpenSSL

/-- Each context and SSL object identifier denotes one lifetime. Allocation,
read-only observations, SSL-level configuration and CTX writes stay distinct. -/
inductive Event where
  | writeContext (ctx : Nat)
  | beginSSL (ctx ssl : Nat)
  | writeSSL (ssl : Nat)
  | read
  deriving DecidableEq, BEq

def creationStarted (events : List Event) (ctx index : Nat) : Bool :=
  (events.take index).any fun event => match event with
    | .beginSSL parent _ => parent == ctx
    | _ => false

def phases (events : List Event) : ResourcePhasePolicy Nat Nat Unit Prop :=
  .single (fun _ _ => True) (fun ctx i => events[i]? = some (.writeContext ctx))
    (fun ctx i => creationStarted events ctx i = true)

end CWE.OpenSSL

namespace CWE
open OpenSSL

/-- CWE-593. The actual mutation targets the same OpenSSL context after
creation of an SSL object from that context began. -/
def OpenSSLContextModifiedAfterSSLCreation (events : List Event) (ctx index : Nat) : Prop :=
  events[index]? = some (.writeContext ctx) ∧ creationStarted events ctx index = true

instance (events : List Event) (ctx index : Nat) : Decidable (OpenSSLContextModifiedAfterSSLCreation events ctx index) := by
  unfold OpenSSLContextModifiedAfterSSLCreation
  infer_instance

namespace OpenSSL

theorem phase_iff (t : List Event) (c i : Nat) :
    OpenSSLContextModifiedAfterSSLCreation t c i ↔ OperationInWrongPhase (phases t) c i := by
  rw [phases, ResourcePhasePolicy.single_wrongPhase_iff]
  exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩

theorem context_order : OpenSSLContextModifiedAfterSSLCreation [.beginSSL 4 9, .writeContext 4] 4 1 := by decide
theorem unrelated_context : ¬ OpenSSLContextModifiedAfterSSLCreation [.beginSSL 4 9, .writeContext 5] 5 1 := by decide
theorem session_option : ¬ OpenSSLContextModifiedAfterSSLCreation [.beginSSL 4 9, .writeSSL 9] 4 1 := by decide
/-- A separate policy can freeze the SSL object's options at this point.
A wrong-phase write under that policy still targets the child, not its CTX. -/
def frozenSession (events : List Event) (isFrozen : Nat → Nat → Prop) : ResourcePhasePolicy Nat Nat Unit Prop :=
  .single (fun _ _ => True) (fun ssl i => events[i]? = some (.writeSSL ssl)) isFrozen

theorem other_phase (isFrozen : Nat → Nat → Prop) (frozen : isFrozen 9 1) :
    OperationInWrongPhase (frozenSession [.beginSSL 4 9, .writeSSL 9] isFrozen) 9 1 ∧
    ¬ OpenSSLContextModifiedAfterSSLCreation [.beginSSL 4 9, .writeSSL 9] 4 1 :=
  ⟨(ResourcePhasePolicy.single_wrongPhase_iff ..).mpr ⟨trivial, rfl, frozen⟩, session_option⟩

theorem configured_first : ¬ OpenSSLContextModifiedAfterSSLCreation [.writeContext 4, .beginSSL 4 9] 4 0 := by decide

/-- Scope the identity check to a child actually created before this mutation.
Whether that child's accepted credentials prove its principal is independent. -/
def affectedAuthentication (t : List Event) (ctx index : Nat) (child : S → Nat) (m : Authentication S I E) :
    Authentication S I E :=
  { m with inScope := fun s => m.inScope s ∧ OpenSSLContextModifiedAfterSSLCreation t ctx index ∧
      (t.take index).contains (.beginSSL ctx (child s)) = true }

theorem to_1390 {t ctx index} {child : S → Nat} {m : Authentication S I E} {s}
    (mutation : OpenSSLContextModifiedAfterSSLCreation t ctx index)
    (sameChild : (t.take index).contains (.beginSSL ctx (child s)) = true)
    (applies : m.Applies s) (accepted : m.check s = some true) (unsupported : ¬ m.Proven s) :
    WeakAuthentication (affectedAuthentication t ctx index child m) s := by
  apply (weakAuthentication_iff_unsupported_acceptance ..).mpr
  exact ⟨⟨⟨⟨applies.1.1, mutation, sameChild⟩, applies.1.2⟩, applies.2⟩, accepted, unsupported⟩

theorem sufficient_child {t ctx index} {child : S → Nat} {m : Authentication S I E} {s}
    (mutation : OpenSSLContextModifiedAfterSSLCreation t ctx index) (sufficient : m.CheckSufficient s) :
    OpenSSLContextModifiedAfterSSLCreation t ctx index ∧
      ¬ WeakAuthentication (affectedAuthentication t ctx index child m) s :=
  ⟨mutation, fun weak => weak.2.2 sufficient⟩

end OpenSSL
end CWE
