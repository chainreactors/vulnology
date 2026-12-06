import Vulnology.CWE.Deserialization

namespace CWE.Deserialization

def Model.fromDecoder {W O V E : Type} (decode : W → Except E V) (trusted : O → Bool)
    (admissible : DataOrigin.Item W O → Prop) (valid : V → Prop) : Model Unit W O V where
  trusted _ := trusted
  admissible _ := admissible
  decode _ wire := (decode wire).toOption
  valid _ := valid

theorem Model.fromDecoder_ensures_iff {W O V E : Type} (decode : W → Except E V) (trusted : O → Bool)
    (admissible : DataOrigin.Item W O → Prop) (valid : V → Prop) (origin : O) :
    (Model.fromDecoder decode trusted admissible valid).ensures () origin ↔
    ∀ w v, admissible ⟨w, origin⟩ → decode w = .ok v → valid v := by
  constructor
  · intro good w v admitted result
    exact good w v admitted (by simp [Model.fromDecoder, result, Except.toOption])
  · intro good w v admitted result
    change (decode w).toOption = some v at result
    cases actual : decode w with
    | error _ => simp [actual, Except.toOption] at result
    | ok value =>
      have same : value = v := by simpa [actual, Except.toOption] using result
      exact good w v admitted (same ▸ actual)

theorem Model.refused {B W O V : Type} (m : Model B W O V) (b : B) (item : DataOrigin.Item W O)
    (noneReturned : m.decode b item.field = none) : ¬ DeserializationOfUntrustedData m b item := by
  rintro ⟨_, _, ⟨v, returned⟩, _⟩
  rw [noneReturned] at returned
  contradiction

end CWE.Deserialization
