import Vulnology.CWE.EncryptionIv
import Vulnology.CWE.SealedLabelSource

namespace CWE.EncryptionIV.Envelope

/-- The existing authenticated-envelope trial exposes key width. Its private
key identity and 96-bit nonce are absent. Completions preserve the entire trial. -/
structure Pair where
  first : SealedLabel.Go.Trial
  second : SealedLabel.Go.Trial
  sameWidth : first.keyBits = second.keyBits

abbrev Nonce := Fin (2^96)
def Pair.uses (e : Pair) (identity : Bool → Nat) (nonce : Bool → Nonce) :
    EncryptionVectorUse Bool (Nat × Nat) Unit Nonce Unit where
  schemes := ⟨fun _ _ => True⟩
  encrypts := fun call k _ v _ =>
    k = ((if call then e.second else e.first).keyBits,identity call) ∧ v = nonce call
  nonceMethod := fun _ => True

/-- Go's random-nonce GCM contract bounds the total encryptions under one
key. This criterion presupposes the reviewed random-nonce construction. -/
def randomGCM (total : Nat) : IVRequirements (Nat × Nat) Unit Unit where
  usesIV := fun _ => True
  requiresUnique := fun _ => True
  requiresUnpredictable := fun _ => False
  sufficientlyUnique := fun _ _ _ => total ≤ 2^32
  sufficientlyUnpredictable := fun _ _ _ => True

theorem Pair.opaque_nonce (e : Pair) :
    (∃ n, ReusingNonceKeyPair (e.uses (fun _ => 0) n) false true) ∧
    (∃ n, ¬ ReusingNonceKeyPair (e.uses (fun _ => 0) n) false true) := by
  refine ⟨⟨fun _ => 0,by decide,(e.first.keyBits,0),0,?_,?_⟩,?repaired⟩
  · exact ⟨(),(),trivial,⟨rfl,rfl⟩,trivial⟩
  · exact ⟨(),(),trivial,⟨by simp [e.sameWidth],rfl⟩,trivial⟩
  case repaired =>
    refine ⟨fun c => if c then 1 else 0,?_⟩
    rintro ⟨_,k,v,⟨_,_,_,⟨_,left⟩,_⟩,⟨_,_,_,⟨_,right⟩,_⟩⟩
    have bad : (0 : Nonce) = 1 := left.symm.trans right
    exact (by decide : (0 : Nonce) ≠ 1) bad

theorem Pair.opaque_volume (e : Pair) (identity : Bool → Nat) (nonce : Bool → Nonce) (total : Nat) (c : Bool) :
    GenerationOfWeakInitializationVector (e.uses identity nonce) (randomGCM total) c ↔ 2^32 < total := by
  simp [GenerationOfWeakInitializationVector,RandomScheme.Failure,uses,randomGCM,IVRequirements.shortfall]

inductive Error where | prior (cause : SealedLabel.Go.Error) | unavailable | differentWidths
  deriving DecidableEq

def inspect (r : SealedLabel.Go.Report) (src sr rr : String) (a : SealedLabel.Go.Review)
    (studyRev : String) (study : SealedLabel.Go.Study) : Except Error Pair := do
  let _ ← (SealedLabel.Go.inspect r src sr rr a studyRev study).mapError Error.prior
  let first ← CheckedInput.require .unavailable (r.trials[1]?)
  let second ← CheckedInput.require .unavailable (r.trials[3]?)
  if h : first.keyBits = second.keyBits then return ⟨first,second,h⟩
  else throw .differentWidths

theorem verified {inspected : Except Error Pair} (ok : inspected.toOption.isSome = true) :
    ∃ e, inspected = .ok e ∧
      ((∃ n, ReusingNonceKeyPair (e.uses (fun _ => 0) n) false true) ∧
       (∃ n, ¬ ReusingNonceKeyPair (e.uses (fun _ => 0) n) false true)) ∧
      ∀ ids ns total c, GenerationOfWeakInitializationVector (e.uses ids ns) (randomGCM total) c ↔ 2^32 < total := by
  cases inspected with
  | error _ => contradiction
  | ok e => exact ⟨e,rfl,e.opaque_nonce,e.opaque_volume⟩

end CWE.EncryptionIV.Envelope
