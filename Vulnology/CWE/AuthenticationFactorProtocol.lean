import Vulnology.CWE.AuthenticationProtocol

/-! Factor classification is trusted verifier output. Each presented proof
must bind issuer, claimed identity and current challenge via the EXISTING
credential semantics. Distinct classes are an explicit abstraction of factors;
no physical independence or cryptographic implementation is inferred from a
pair of labels. The generic model supports arbitrary approved factor classes. -/
namespace CWE.AuthenticationFactorProtocol

open AuthenticationProtocol

inductive Kind where
  | knowledge | possession | inherence
  deriving DecidableEq

structure Proof where
  kind : Kind
  credential : Credential
  deriving DecidableEq

def usable (request : Request) (proof : Proof) : Prop :=
  valid { request with credential := some proof.credential }

instance (request : Request) (proof : Proof) : Decidable (usable request proof) :=
  inferInstanceAs (Decidable (valid { request with credential := some proof.credential }))

def verifiedProofs (request : Request) (proofs : List Proof) : List Proof :=
  proofs.filter (fun proof => decide (usable request proof))

def distinctUsable (request : Request) (proofs : List Proof) : Prop :=
  ∃ first ∈ proofs, ∃ second ∈ proofs,
    usable request first ∧ usable request second ∧ first.kind ≠ second.kind

instance (request : Request) (proofs : List Proof) : Decidable (distinctUsable request proofs) := by
  unfold distinctUsable
  infer_instance

def repaired (request : Request) (proofs : List Proof) : Option Bool :=
  some (decide (distinctUsable request proofs))

def singleFactor (request : Request) (proofs : List Proof) : Option Bool :=
  some (proofs.any (fun proof => decide (usable request proof)))

def countCredentials (request : Request) (proofs : List Proof) : Option Bool :=
  some (decide (2 ≤ (verifiedProofs request proofs).length))

def kindsOnly (_ : Request) (proofs : List Proof) : Option Bool :=
  some (proofs.any (fun first => proofs.any (fun second => first.kind != second.kind)))

end CWE.AuthenticationFactorProtocol
