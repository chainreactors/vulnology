import Vulnology.CWE.EncryptionIvStream
import Vulnology.Mod.CallerSpecification

namespace CWE

namespace EncryptionIV.CBC

variable {C K P V L : Type} {m : EncryptionVectorUse C K P V L}
  {cbc : P → Prop} {r : IVRequirements K P L} {c : C}

theorem weakIV (bad : GenerationOfPredictableIVWithCBCMode m cbc r c)
    (duty : ∀ p, cbc p → r.usesIV p ∧ r.requiresUnpredictable p) :
    GenerationOfWeakInitializationVector m r c := by
  obtain ⟨law, applied, key, method, iv, used, mode, predictable⟩ := bad
  obtain ⟨uses, required⟩ := duty method mode
  exact ⟨law, applied, key, method, iv, used, uses, Or.inr ⟨required, predictable⟩⟩

def caller (m : EncryptionVectorUse C K P V L) (cbc : P → Prop) (r : IVRequirements K P L)
    (required : C → K → P → CallerSpecification.Origin → Prop) :
    CallerSpecification.Model C K P L Unit where
  behavior _ := {
    inScope := fun _ => True
    specified := fun _ _ method => cbc method
    performs := fun call key method law => m.schemes.applied call law ∧ ∃ iv, m.encrypts call key method iv law
    conforms := fun _ key method law => r.sufficientlyUnpredictable key method law }
  required := fun call key method origin _ => required call key method origin

theorem caller_iff {required : C → K → P → CallerSpecification.Origin → Prop} :
    ImproperFollowingOfSpecificationByCaller (caller m cbc r required) c ↔
      ∃ law key method iv origin, m.schemes.applied c law ∧ m.encrypts c key method iv law ∧
        cbc method ∧ ¬ r.sufficientlyUnpredictable key method law ∧ required c key method origin := by
  constructor
  · rintro ⟨origin, _, _, key, method, law, ⟨mode, duty⟩, ⟨applied, iv, used⟩, bad⟩
    exact ⟨law, key, method, iv, origin, applied, used, mode, bad, duty⟩
  · rintro ⟨law, key, method, iv, origin, applied, used, mode, bad, duty⟩
    exact ⟨origin, (), trivial, key, method, law, ⟨mode, duty⟩, ⟨applied, iv, used⟩, bad⟩

theorem caller_violation (bad : GenerationOfPredictableIVWithCBCMode m cbc r c)
    {required : C → K → P → CallerSpecification.Origin → Prop}
    (duty : ∀ k p v l, m.encrypts c k p v l → cbc p → ∃ origin, required c k p origin) :
    ImproperFollowingOfSpecificationByCaller (caller m cbc r required) c := by
  obtain ⟨law, applied, key, method, iv, used, mode, predictable⟩ := bad
  obtain ⟨origin, applies⟩ := duty key method iv law used mode
  exact caller_iff.mpr ⟨law, key, method, iv, origin, applied, used, mode, predictable, applies⟩

end EncryptionIV.CBC
end CWE

namespace CWE.EncryptionIV

def Stream.predictableCBC (s : Stream) (d : Draws) (c : Nat) : Prop :=
  GenerationOfPredictableIVWithCBCMode (s.model d) (· = .cbc) (s.requirements d) c

theorem Stream.predictableCBC_iff (s : Stream) (d : Draws) (c : Nat) :
    s.predictableCBC d c ↔ GenerationOfWeakInitializationVector (s.model d) (s.requirements d) c := by
  constructor
  · exact fun h => CBC.weakIV h (fun _ mode => ⟨trivial, mode⟩)
  · intro h
    cases s with
    | counter n fits => exact False.elim (counter_no_weak_iv n fits d c h)
    | random enough =>
      obtain ⟨law, applied, key, method, iv, used, _, shortfall⟩ := h
      have mode : method = .cbc := used.1
      refine ⟨law, applied, key, method, iv, used, mode, ?_⟩
      rcases shortfall with ⟨unique, _⟩ | ⟨_, predictable⟩
      · change method = .gcm at unique
        cases mode.symm.trans unique
      · exact predictable

theorem different_draws_can_be_predictable :
    let draws : Draws := fun n => if n = 0 then some 0 else some 1
    draws 0 ≠ draws 1 ∧ (Stream.random false).predictableCBC draws 0 ∧ (Stream.random false).predictableCBC draws 1 := by
  dsimp only
  refine ⟨by decide, ?_, ?_⟩ <;> rw [CWE.EncryptionIV.Stream.predictableCBC_iff, CWE.EncryptionIV.random_weak_iff] <;> decide

theorem unique_shortfall_without_cbc :
    let m := samples (fun c => c / 2)
    GenerationOfWeakInitializationVector m uniqueOnly 0 ∧ ¬ GenerationOfPredictableIVWithCBCMode m (fun _ => False) uniqueOnly 0 := by
  refine ⟨CWE.EncryptionIV.unique_shortfall_without_330.1, ?_⟩
  rintro ⟨_, _, _, _, _, _, mode, _⟩
  exact mode

theorem predictable_without_caller_duty :
    let s := Stream.random false
    let d : Draws := fun _ => some 0
    s.predictableCBC d 0 ∧ ¬ ImproperFollowingOfSpecificationByCaller (CBC.caller (s.model d) (· = .cbc) (s.requirements d) (fun _ _ _ _ => False)) 0 := by
  constructor
  · rw [CWE.EncryptionIV.Stream.predictableCBC_iff, CWE.EncryptionIV.random_weak_iff]
    decide
  · intro h
    obtain ⟨_, _, _, _, _, _, _, _, _, duty⟩ := CWE.EncryptionIV.CBC.caller_iff.mp h
    exact duty

end CWE.EncryptionIV
