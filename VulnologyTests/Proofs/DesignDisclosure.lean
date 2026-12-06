import Vulnology.CWE.DesignDisclosure

namespace VulnologyTests.Proofs.DesignDisclosure

theorem case_656_knowledge_only : (
open CWE CWE.DesignDisclosure in ∀ {P D : Type} [DecidableEq D] (w : DesignKnowledge P D) (d : D), (w.disclose d).context = w.context ∧ (w.disclose d).known d = true ∧ ∀ q ≠ d, (w.disclose d).known q = w.known q
) :=
by intro P D inst w d; exact CWE.DesignDisclosure.same_context w d

theorem case_656_non_design_information : (
open CWE CWE.DesignDisclosure in ∀ {P T C D : Type} [DecidableEq D] {m : DesignDisclosure P T C D} {w : DesignKnowledge P D} {t : T} {c : C} {d : D}, (m.role c d).partOfDesign = false → ¬ RelianceOnSecurityThroughObscurity m w t c d
) :=
by intro P T C D inst m w t c d h; exact CWE.DesignDisclosure.not_design h

theorem case_656_previously_ineffective : (
open CWE CWE.DesignDisclosure in ∀ {P T C D : Type} [DecidableEq D] {m : DesignDisclosure P T C D} {w : DesignKnowledge P D} {t : T} {c : C} {d : D}, ¬ m.protection.sufficient c w t → ¬ RelianceOnSecurityThroughObscurity m w t c d
) :=
by intro P T C D inst m w t c d h; exact CWE.DesignDisclosure.baseline_failed h

theorem case_656_retained_strength : (
open CWE CWE.DesignDisclosure in ∀ {P T C D : Type} [DecidableEq D] {m : DesignDisclosure P T C D} {w : DesignKnowledge P D} {t : T} {c : C} {d : D}, m.protection.sufficient c (w.disclose d) t → ¬ RelianceOnSecurityThroughObscurity m w t c d
) :=
by intro P T C D inst m w t c d h; exact CWE.DesignDisclosure.retained h

theorem case_656_to_693 : (
open CWE CWE.DesignDisclosure in ∀ {P T C D : Type} [DecidableEq D] {m : DesignDisclosure P T C D} {w : DesignKnowledge P D} {t : T} {c : C} {d : D}, RelianceOnSecurityThroughObscurity m w t c d → m.protection.required (w.disclose d) t → (∀ other, other ≠ c → m.protection.definedFor other t → m.protection.applied other (w.disclose d) → ¬ m.protection.sufficient other (w.disclose d) t) → ProtectionMechanismFailure m.protection (w.disclose d) t
) :=
by intro P T C D inst m w t c d weak duty alternatives; exact CWE.DesignDisclosure.to_protection weak duty alternatives

end VulnologyTests.Proofs.DesignDisclosure
