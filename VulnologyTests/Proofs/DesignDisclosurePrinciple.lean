import Vulnology.CWE.DesignDisclosurePrinciple

namespace VulnologyTests.Proofs.DesignDisclosurePrinciple

theorem case_656_to_657 : (
open CWE CWE.DesignDisclosure in ∀ {P T C D A : Type} [DecidableEq D] {m : DesignDisclosure P T C D} {w : DesignKnowledge P D} {t : T} {c : C} {d : D} {a : A} {required retains : A → Bool}, RelianceOnSecurityThroughObscurity m w t c d → required a = true → (retains a = true ↔ m.protection.sufficient c (w.disclose d) t) → SecureDesign.underPrinciple (principle required retains) a
) :=
@CWE.DesignDisclosure.to_design

end VulnologyTests.Proofs.DesignDisclosurePrinciple
