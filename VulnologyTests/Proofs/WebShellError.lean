import Vulnology.CWE.WebShellError

namespace VulnologyTests.Proofs.WebShellError

theorem case_535_meaning : (
open CWE CWE.WebShellError in ∀ {O A I Op C P : Type} {m : Model O A I Op C P} {o p} , WebApplicationExceptionDisclosedByShellError m o p ↔ ∃ a i op c, m.reported o op c a i p
) :=
Iff.rfl

theorem case_535_handled : (
open CWE CWE.WebShellError in ∀ {O A I Op C P : Type} {m : Model O A I Op C P} {o p} , (∀ op c, ¬ m.unhandled o op c) → ¬ WebApplicationExceptionDisclosedByShellError m o p
) :=
CWE.WebShellError.handled

theorem case_535_withheld : (
open CWE CWE.WebShellError in ∀ {O A I Op C P : Type} {m : Model O A I Op C P} {o p} , (∀ a i, ¬ m.obtainable o a p i) → ¬ WebApplicationExceptionDisclosedByShellError m o p
) :=
CWE.WebShellError.withheld

theorem case_535_published : (
open CWE CWE.WebShellError in WebApplicationExceptionDisclosedByShellError (⟨true,true,true,true,true,true,none,none⟩ : Observation).model () ()
) :=
(CWE.WebShellError.Observation.checked _).2 (by decide)

theorem case_535_not_web_code : (
open CWE CWE.WebShellError in ¬ WebApplicationExceptionDisclosedByShellError (⟨false,true,true,true,true,true,none,none⟩ : Observation).model () ()
) :=
(not_congr (CWE.WebShellError.Observation.checked _)).2 (by decide)

theorem case_535_independent_shell_error : (
open CWE CWE.WebShellError in ¬ WebApplicationExceptionDisclosedByShellError (⟨true,false,true,true,true,true,none,none⟩ : Observation).model () ()
) :=
(not_congr (CWE.WebShellError.Observation.checked _)).2 (by decide)

theorem case_535_application_message : (
open CWE CWE.WebShellError in ¬ WebApplicationExceptionDisclosedByShellError (⟨true,true,false,true,true,true,none,none⟩ : Observation).model () ()
) :=
(not_congr (CWE.WebShellError.Observation.checked _)).2 (by decide)

theorem case_535_unrelated_information : (
open CWE CWE.WebShellError in ¬ WebApplicationExceptionDisclosedByShellError (⟨true,true,true,true,false,true,none,none⟩ : Observation).model () ()
) :=
(not_congr (CWE.WebShellError.Observation.checked _)).2 (by decide)

theorem case_535_to_211 : (
open CWE CWE.WebShellError in ∀ {O A I Op C P : Type} {m : Model O A I Op C P} {o p} , WebApplicationExceptionDisclosedByShellError m o p → (∀ a i op c, m.reported o op c a i p → m.provenance.insertion.content.sensitive i) → (∀ op c a, m.shellReports o op c a → m.provenance.externallyGenerates o op a ∧ m.provenance.notDirectlyGeneratedOrControlled o op a) → ExternallyGeneratedSensitiveError m.provenance o
) :=
CWE.WebShellError.to_external_error

theorem case_535_public_indicator : (
open CWE CWE.WebShellError in let v : Observation := ⟨true,true,true,true,true,true,some false,some true⟩; WebApplicationExceptionDisclosedByShellError v.model () () ∧ ¬ ExternallyGeneratedSensitiveError v.model.provenance ()
) :=
CWE.WebShellError.public_diagnostic

end VulnologyTests.Proofs.WebShellError
