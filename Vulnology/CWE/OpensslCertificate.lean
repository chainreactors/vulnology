import Vulnology.CWE.CertificateValidationModel

namespace CWE.OpenSSL

/-- The SSL object lifetime, handshake generation (including session reuse)
and peer certificate identify one validation subject. -/
structure Subject where
  ssl : Nat
  generation : Nat
  certificate : Nat
  deriving DecidableEq, BEq

structure ResultGate where
  subject : Subject
  readAt : Nat
  resultOK : Bool
  controlsUse : Bool

/-- A caller supplies complete evidence of use and its controlling inquiry.
Certificate validity under the required verification policy is independent. -/
structure PeerUse where
  used : Option Subject
  usedAt : Nat
  inquiry : Option ResultGate
  meetsRequirements : Subject → Bool

def PeerUse.authorized (e : PeerUse) : Bool :=
  e.inquiry.any fun g => e.used == some g.subject && g.readAt < e.usedAt && g.resultOK && g.controlsUse

def PeerUse.validation (e : PeerUse) : CertificateValidation Unit (Option Subject) where
  site := ⟨fun _ => True, fun _ => e.used.isSome = true, fun _ => True,
           fun _ => if e.authorized then some true else none⟩
  certificate _ := e.used
  valid _ subject := subject.any e.meetsRequirements = true

end CWE.OpenSSL

namespace CWE
open OpenSSL

/-- CWE-599. A trusted or used OpenSSL peer lacks a prior enforcing success
for this same peer, or the success failed to establish the required policy. -/
def MissingValidationOfOpenSSLCertificate (e : PeerUse) : Prop :=
  e.used.isSome = true ∧ ¬ (e.authorized = true ∧ e.used.any e.meetsRequirements = true)

instance (e : PeerUse) : Decidable (MissingValidationOfOpenSSLCertificate e) := by
  unfold MissingValidationOfOpenSSLCertificate
  infer_instance

namespace OpenSSL

theorem to_295 {e : PeerUse} (h : MissingValidationOfOpenSSLCertificate e) :
    ImproperCertificateValidation e.validation () := by
  refine ⟨⟨trivial, h.1, trivial⟩, ?_⟩
  intro correct
  cases authorized : e.authorized with
  | false =>
    apply Decision.absent_not_correct (e.used.any e.meetsRequirements = true)
    change Decision.Correct _ (if e.authorized then some true else none) at correct
    rw [authorized] at correct
    exact correct
  | true =>
    exact h.2 ⟨authorized, Decision.accepted_implies_property correct (by simp [PeerUse.validation, authorized])⟩

theorem unused {e : PeerUse} (absent : e.used = none) : ¬ MissingValidationOfOpenSSLCertificate e := by
  intro h
  have present := h.1
  simp [absent] at present

theorem adequate {e : PeerUse} (gate : e.authorized = true) (policy : e.used.any e.meetsRequirements = true) :
    ¬ MissingValidationOfOpenSSLCertificate e := fun h => h.2 ⟨gate, policy⟩

def selectedPeer : Subject := ⟨2, 3, 7⟩

def useWith (gate : Option ResultGate) (valid : Bool) : PeerUse :=
  ⟨some selectedPeer, 9, gate, fun _ => valid⟩

theorem absent_inquiry : MissingValidationOfOpenSSLCertificate (useWith none true) := by decide

theorem prior_handshake : MissingValidationOfOpenSSLCertificate
    (useWith (some ⟨{ selectedPeer with generation := 2 }, 4, true, true⟩) true) := by decide

theorem ignored_result : MissingValidationOfOpenSSLCertificate
    (useWith (some ⟨selectedPeer, 4, true, false⟩) true) := by decide

theorem insufficient_policy : MissingValidationOfOpenSSLCertificate
    (useWith (some ⟨selectedPeer, 4, true, true⟩) false) := by decide

/-- An independently defective certificate check can occur even when the
selected OpenSSL operation never uses a peer. -/
theorem other_check {m : CertificateValidation O C} {o} {e : PeerUse}
    (other : ImproperCertificateValidation m o) (noUse : e.used = none) :
    ImproperCertificateValidation m o ∧ ¬ MissingValidationOfOpenSSLCertificate e :=
  ⟨other, unused noUse⟩

end OpenSSL
end CWE
