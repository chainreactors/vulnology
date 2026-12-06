import Vulnology.CWE.WebResourceAuthorization

namespace VulnologyTests.Proofs.WebResourceAuthorization

theorem case_425_all_restricted : (
open CWE CWE.WebResourceAuthorization in ∀ {R : Type} (m : Model R), (∀ r, ¬ DirectRequest m r) ↔ ∀ r, (m.target r).isSome = true → m.restricted r → m.authorization.Applies r → m.adequate r
) :=
CWE.WebResourceAuthorization.all_restricted_iff

theorem case_425_skipped_prerequisite : (
open CWE CWE.WebResourceAuthorization in ∀ {R : Type} {m : Model R} {r : R} {completed : Prop}, (m.target r).isSome = true → m.restricted r → m.authorization.Applies r → (m.authorization.access.intended r → completed) → ¬ completed → m.authorization.access.effective r → DirectRequest m r
) :=
CWE.WebResourceAuthorization.skipped_prerequisite

theorem case_425_restricted_script : (
open CWE CWE.WebResourceAuthorization in let e : Assessment := ⟨some .script, true, true, true, false, none, false⟩; DirectRequest e.model ()
) :=
by decide

theorem case_425_no_policy_requirement : (
open CWE CWE.WebResourceAuthorization in let e : Assessment := ⟨some .url, true, true, false, false, none, true⟩; ¬ DirectRequest e.model ()
) :=
by decide

end VulnologyTests.Proofs.WebResourceAuthorization
