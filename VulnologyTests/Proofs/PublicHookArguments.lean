import Vulnology.CWE.PublicHookArguments

namespace VulnologyTests.Proofs.PublicHookArguments

theorem case_622_meaning : (
open CWE CWE.HookArguments in ∀ {C F H A : Type} {m : Context C F H A} {c f h} , ImproperPublicHookArgumentValidation m c f h ↔ m.installed f h ∧ m.userAccessible f ∧ m.invoked c f h ∧ m.complete c h ∧ ImproperInputValidation (m.validation c h) (m.arguments c)
) :=
Iff.rfl

theorem case_622_correct_tuple : (
open CWE CWE.HookArguments in ∀ {C F H A : Type} {m : Context C F H A} {c f h} , (m.validation c h).Correct (m.arguments c) → ¬ ImproperPublicHookArgumentValidation m c f h
) :=
CWE.HookArguments.correct_tuple

theorem case_622_other_binding : (
open CWE CWE.HookArguments in ∀ {C F H A : Type} {m : Context C F H A} {c f h} , ¬ m.installed f h → ¬ ImproperPublicHookArgumentValidation m c f h
) :=
CWE.HookArguments.other_binding

theorem case_622_omitted : (
open CWE CWE.HookArguments in ImproperPublicHookArgumentValidation (⟨true,true,true,true,true,true,none⟩ : Observation).context () () ()
) :=
(CWE.HookArguments.Observation.checked _).2 (by decide)

theorem case_622_wrong_decision : (
open CWE CWE.HookArguments in ImproperPublicHookArgumentValidation (⟨true,true,true,true,true,false,some true⟩ : Observation).context () () ()
) :=
(CWE.HookArguments.Observation.checked _).2 (by decide)

theorem case_622_proper_rejection : (
open CWE CWE.HookArguments in ¬ ImproperPublicHookArgumentValidation (⟨true,true,true,true,true,false,some false⟩ : Observation).context () () ()
) :=
(not_congr (CWE.HookArguments.Observation.checked _)).2 (by decide)

theorem case_622_not_public : (
open CWE CWE.HookArguments in ¬ ImproperPublicHookArgumentValidation (⟨true,false,true,true,true,true,none⟩ : Observation).context () () ()
) :=
(not_congr (CWE.HookArguments.Observation.checked _)).2 (by decide)

theorem case_622_other_call : (
open CWE CWE.HookArguments in ¬ ImproperPublicHookArgumentValidation (⟨true,true,false,true,true,true,none⟩ : Observation).context () () ()
) :=
(not_congr (CWE.HookArguments.Observation.checked _)).2 (by decide)

theorem case_622_unknown_trace : (
open CWE CWE.HookArguments in ¬ ImproperPublicHookArgumentValidation (⟨true,true,true,false,true,true,none⟩ : Observation).context () () ()
) :=
(not_congr (CWE.HookArguments.Observation.checked _)).2 (by decide)

theorem case_622_to_20 : (
open CWE CWE.HookArguments in ∀ {C F H A : Type} {m : Context C F H A} {c f h} , ImproperPublicHookArgumentValidation m c f h → ImproperInputValidation (m.validation c h) (m.arguments c)
) :=
CWE.HookArguments.to_input_validation

theorem case_622_without_hook : (
open CWE CWE.HookArguments in let v : Observation := ⟨false,true,true,true,true,true,none⟩; ImproperInputValidation (v.context.validation () ()) () ∧ ¬ ImproperPublicHookArgumentValidation v.context () () ()
) :=
CWE.HookArguments.unhooked_input_violation

end VulnologyTests.Proofs.PublicHookArguments
