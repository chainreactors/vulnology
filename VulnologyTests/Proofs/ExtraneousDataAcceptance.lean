import Vulnology.CWE.ExtraneousDataAcceptance

namespace VulnologyTests.Proofs.ExtraneousDataAcceptance

theorem case_349_admitted_but_untrusted_use : (
open CWE CWE.DataOrigin in ¬ AcceptanceOfExtraneousUntrustedData (·.origin) (⟨[⟨1,true⟩],[⟨2,false⟩],[⟨2,false⟩],[]⟩ : DataProcessing Nat Bool)
) :=
by decide

theorem case_349_blanket_admission : (
open CWE CWE.DataOrigin in ∀ {F O : Type} {trusted : Item F O → Bool} (p : DataProcessing F O), (∃ base ∈ p.processing, trusted base = true) → (∃ x ∈ p.accompanying, trusted x = false) → (∀ x ∈ p.accompanying, trusted x = false → p.admitsAsTrusted x) → AcceptanceOfExtraneousUntrustedData trusted p
) :=
@CWE.DataProcessing.blanket_admission

end VulnologyTests.Proofs.ExtraneousDataAcceptance
