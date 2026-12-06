import Vulnology.CWE.InformationExposureExamples

namespace CWE

/-- The information, the encrypted artifact, the selected scheme and the
disposition all refer to the same occurrence. Scheme identity includes its
configuration. The required level can express an application-specific objective. -/
structure EncryptionStrength (Occurrence Artifact Data Scheme Level : Type) where
  content : InformationContent Occurrence Artifact Data
  encrypted : Occurrence → Artifact → Data → Scheme → Prop
  stored : Occurrence → Artifact → Prop
  transmitted : Occurrence → Artifact → Prop
  sound : Scheme → Prop
  required : Occurrence → Data → Level → Prop
  meets : Occurrence → Data → Scheme → Level → Prop

def EncryptionStrength.Duty (m : EncryptionStrength O A D S L) (o : O) (a : A) (d : D) (s : S) (l : L) : Prop :=
  m.content.SensitiveAt o a d ∧ m.encrypted o a d s ∧ (m.stored o a ∨ m.transmitted o a) ∧
  m.sound s ∧ m.required o d l

def InadequateEncryptionStrength (m : EncryptionStrength O A D S L) (o : O) : Prop :=
  ∃ a d s l, m.Duty o a d s l ∧ ¬ m.meets o d s l

namespace EncryptionStrength

theorem sufficient {m : EncryptionStrength O A D S L} {o}
    (adequate : ∀ a d s l, m.Duty o a d s l → m.meets o d s l) : ¬ InadequateEncryptionStrength m o :=
  fun ⟨a,d,s,l,duty,gap⟩ => gap (adequate a d s l duty)

theorem no_disposition {m : EncryptionStrength O A D S L} {o}
    (localOnly : ∀ a, ¬ m.stored o a ∧ ¬ m.transmitted o a) : ¬ InadequateEncryptionStrength m o := by
  rintro ⟨a,_,_,_,⟨_,_,disposition,_,_⟩,_⟩
  exact disposition.elim (localOnly a).1 (localOnly a).2

theorem unsound_only {m : EncryptionStrength O A D S L} {o}
    (unsound : ∀ a d s, m.encrypted o a d s → ¬ m.sound s) : ¬ InadequateEncryptionStrength m o := by
  rintro ⟨a,d,s,_,⟨_,encrypted,_,sound,_⟩,_⟩
  exact unsound a d s encrypted sound

end EncryptionStrength
end CWE
