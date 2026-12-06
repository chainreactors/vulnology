import Vulnology.CWE.EncryptionStrength
import Vulnology.CWE.HashResistance
import Vulnology.CWE.ProtectionMechanism

namespace CWE.EncryptionStrength

theorem protection {m : EncryptionStrength O A D S L} {o} (p : Protection O T C) (t : T)
    (bad : InadequateEncryptionStrength m o) (needed : p.required o t)
    (defends : ∀ c, p.definedFor c t → p.applied c o → p.sufficient c o t →
      ∀ a d s l, m.Duty o a d s l → m.meets o d s l) : ProtectionMechanismFailure p o t := by
  obtain ⟨a,d,s,l,duty,gap⟩ := bad
  exact ⟨needed, fun ⟨c,h,used,ok⟩ => gap (defends c h used ok a d s l duty)⟩

theorem alternate_control {m : EncryptionStrength O A D S L} {o} (bad : InadequateEncryptionStrength m o) :
    ∃ p : Protection O Unit Unit, InadequateEncryptionStrength m o ∧ p.required o () ∧
      ¬ ProtectionMechanismFailure p o () := by
  let p : Protection O Unit Unit := ⟨fun _ _ => True, fun _ _ => True, fun _ _ => True, fun _ _ _ => True⟩
  exact ⟨p,bad,trivial,Protection.effective (m := p) (c := ()) trivial trivial trivial⟩

/-- The hash must be a component on which this encryption guarantee depends.
A digest used solely for a catalogue index supplies no such dependency. -/
theorem hash_component {h : HashSecurity U H R} {u hash} (weak : UseOfWeakHash h u hash)
    {m : EncryptionStrength O A D S L} {o a d s l} (duty : m.Duty o a d s l)
    (component : S → H → Prop) (selected : component s hash)
    (requiresResistance : ∀ k, component s k → h.used u k → ∀ p, h.expected u p →
      m.meets o d s l → ¬ h.Attainable u k p) : InadequateEncryptionStrength m o := by
  obtain ⟨used,p,expected,attainable⟩ := weak
  exact ⟨a,d,s,l,duty,fun enough => requiresResistance hash selected used p expected enough attainable⟩

theorem stored_digest_alone {h : HashSecurity U H R} {u hash} (weak : UseOfWeakHash h u hash) :
    ∃ m : EncryptionStrength Unit Unit Unit Unit Unit, UseOfWeakHash h u hash ∧ m.stored () () ∧
      m.content.SensitiveAt () () () ∧ ¬ InadequateEncryptionStrength m () := by
  let m : EncryptionStrength Unit Unit Unit Unit Unit :=
    ⟨⟨fun _ => True, fun _ _ => True, fun _ _ => True, fun _ => True⟩,fun _ _ _ _ => False,
      fun _ _ => True,fun _ _ => False,fun _ => True,fun _ _ _ => True,fun _ _ _ _ => False⟩
  exact ⟨m,weak,trivial,⟨trivial,trivial,trivial,trivial⟩,fun ⟨_,_,_,_,duty,_⟩ => duty.2.1⟩

end CWE.EncryptionStrength
