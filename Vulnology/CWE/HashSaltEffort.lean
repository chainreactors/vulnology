import Vulnology.CWE.HashSalt
import Vulnology.CWE.PasswordHashEffort

namespace CWE.HashSalt

/-- The cost assessment must apply to the selected hash of the same input.
Neither a missing nor a predictable salt supplies that independent bound. -/
theorem effort {m : Use O S R V} {w : PasswordHashWork O S W} {o s}
    (protectedUse : m.protected o s) (generation : m.hash.used o s → w.generated o s)
    (password : w.passwordInput o) (bound : ∃ cost, w.offlineTest o s cost ∧ w.affordable o cost) :
    PasswordHashWithInsufficientEffort w o s := ⟨generation protectedUse.1, password, bound⟩

def publicRecord : Record := ⟨true,true,some "public edition"⟩
def bareRecord : Record := {publicRecord with salt := none}

theorem closed_records : OneWayHashWithoutSalt bareRecord.use () () ∧
    ¬ OneWayHashWithPredictableSalt bareRecord.use literalOrigin () () ∧
    ¬ OneWayHashWithoutSalt publicRecord.use () () ∧
    OneWayHashWithPredictableSalt publicRecord.use literalOrigin () () := by
  rw [Record.absent_iff, Record.public_literal_iff, Record.absent_iff, Record.public_literal_iff]
  decide

theorem without_affordability (w : PasswordHashWork Unit Unit Nat)
    (outside : ∀ cost, w.offlineTest () () cost → ¬ w.affordable () cost) :
    (OneWayHashWithoutSalt bareRecord.use () () ∧ OneWayHashWithPredictableSalt publicRecord.use literalOrigin () ()) ∧
      ¬ PasswordHashWithInsufficientEffort w () () := by
  refine ⟨⟨closed_records.1, closed_records.2.2.2⟩, ?_⟩
  rintro ⟨_, _, cost, test, cheap⟩
  exact outside cost test cheap

theorem variable_alternatives : let f : Forecast Unit Bool := ⟨fun _ => some false, fun _ _ => True⟩
    ¬ f.exactLimit.shortfall () := by
  intro f
  rintro ⟨v, ⟨_, _, all⟩, _⟩
  exact Bool.noConfusion ((all false trivial).trans (all true trivial).symm)

end CWE.HashSalt
