import Vulnology.CWE.InformationChoice
import Vulnology.CWE.DataAuthenticity

namespace CWE.InformationChoice

/-- A weaker available source need not make the selected datum invalid.
The receipt ties the actual selection to its acceptance and the omitted
origin check. Both invalidity and rejection by the corrected check are independent evidence. -/
theorem omitted_origin_check (m : InformationChoice B O I P) (auth : DataAuthenticity R)
    (receipt : B → I → R) {b i} (weak : UseOfLessTrustedSource m b i)
    (scope : auth.verification.site.inScope (receipt b i))
    (required : auth.verification.site.mustValidate (receipt b i))
    (delivery : m.uses b i → auth.verification.site.received (receipt b i) ∧ auth.accepts (receipt b i))
    (omitted : ∀ other d, m.origin b ≠ m.origin other → m.offers other i → m.Lower b other i d →
      auth.verification.site.check (receipt b i) = none)
    (invalid : ¬ auth.valid (receipt b i)) (corrected : auth.rejectedWithAdequateVerification (receipt b i)) :
    InsufficientVerificationOfDataAuthenticity auth (receipt b i) := by
  obtain ⟨used, _, other, distinct, offers, d, lower⟩ := weak
  obtain ⟨received, accepted⟩ := delivery used
  refine ⟨⟨scope, received, required⟩, ?_, accepted, invalid, corrected⟩
  change ¬ Decision.Correct _ (auth.verification.site.check (receipt b i))
  rw [omitted other d distinct offers lower]
  exact Decision.absent_not_correct _

theorem genuine_lower_source :
    ∃ (m : InformationChoice Bool Bool Unit Unit) (auth : DataAuthenticity Unit),
      UseOfLessTrustedSource m false () ∧ auth.accepts () ∧ auth.valid () ∧
        ¬ InsufficientVerificationOfDataAuthenticity auth () := by
  let m : InformationChoice Bool Bool Unit Unit :=
    ⟨id, fun _ _ => True, fun b _ => b = false, fun b _ _ _ => b = true⟩
  let auth : DataAuthenticity Unit := ⟨⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => some true⟩,
    fun _ => True⟩, fun _ => True, fun _ => True, fun _ => False⟩
  refine ⟨m, auth, ⟨rfl, trivial, true, by decide, trivial, .verification, fun _ _ => rfl, ?_⟩,
    trivial, trivial, fun h => h.2.2.2.1 trivial⟩
  intro backwards
  exact Bool.noConfusion (backwards () rfl)

end CWE.InformationChoice
