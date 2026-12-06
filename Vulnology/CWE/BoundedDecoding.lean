import Vulnology.CWE.CompressedInput

namespace CWE.CompressedIntake

/-- A bounded decoder must return the actual content in order when it fits,
or report the budget failure on oversize valid inputs. The policy in this
adapter concerns the returned octets, not a bound on total process memory. -/
def bounded (encoded : I → Nat) (decoded : I → Option Nat) (run : I → Nat → Except E (List B))
    (represents : I → List B → Prop) (limitError : E) (budget : Nat) : CompressedIntake I (Except E (List B)) where
  denotes i s := encoded i = s.encoded ∧ decoded i = some s.decoded
  handling i observed := observed = run i budget
  conforms i s observed := if s.decoded ≤ budget then
    ∃ bytes, observed = .ok bytes ∧ represents i bytes ∧ bytes.length = s.decoded
    else observed = .error limitError

theorem of_bounded_decoder (encoded : I → Nat) (decoded : I → Option Nat)
    (run : I → Nat → Except E (List B)) (represents : I → List B → Prop) (limitError : E)
    (correct : ∀ i budget size, decoded i = some size →
      (size ≤ budget → ∃ bytes, run i budget = .ok bytes ∧ represents i bytes ∧ bytes.length = size) ∧
      (budget < size → run i budget = .error limitError)) (budget : Nat) (review : CompressionReview) :
    ¬ ImproperHandlingOfHighlyCompressedData (bounded encoded decoded run represents limitError budget) review := by
  apply controlled
  rintro i s _ ⟨_,size⟩ _ _ rfl
  obtain ⟨fits,over⟩ := correct i budget s.decoded size
  by_cases room : s.decoded ≤ budget
  · simpa [bounded, room] using fits room
  · simpa [bounded, room] using over (Nat.lt_of_not_ge room)

end CWE.CompressedIntake
