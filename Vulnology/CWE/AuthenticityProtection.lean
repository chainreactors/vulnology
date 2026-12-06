import Vulnology.CWE.DataAuthenticity
import Vulnology.CWE.ProtectionMechanism

namespace CWE.DataAuthenticity

theorem authenticity_defense {m : DataAuthenticity R} {r : R} (p : Protection R T C) (threat : T)
    (required : p.required r threat)
    (protects : ∀ c, p.definedFor c threat → p.applied c r → p.sufficient c r threat →
      m.accepts r → m.valid r)
    (bad : InsufficientVerificationOfDataAuthenticity m r) : ProtectionMechanismFailure p r threat := by
  refine ⟨required, ?_⟩
  rintro ⟨c, defined, applied, sufficient⟩
  exact bad.2.2.2.1 (protects c defined applied sufficient bad.2.2.1)

theorem unrelated_defense :
    ∃ (m : DataAuthenticity Unit) (p : Protection Unit Unit Unit),
      InsufficientVerificationOfDataAuthenticity m () ∧ p.required () () ∧ ¬ ProtectionMechanismFailure p () () := by
  let v : InputValidation Unit := ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => none⟩, fun _ => False⟩
  let m : DataAuthenticity Unit := ⟨v, fun _ => False, fun _ => True, fun _ => True⟩
  let p : Protection Unit Unit Unit := ⟨fun _ _ => True, fun _ _ => True, fun _ _ => True, fun _ _ _ => True⟩
  exact ⟨m, p, ⟨⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _, trivial, id, trivial⟩,
    trivial, fun fail => fail.2 ⟨(), trivial, trivial, trivial⟩⟩

end CWE.DataAuthenticity
