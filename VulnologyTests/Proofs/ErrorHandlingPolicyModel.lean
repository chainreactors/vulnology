import Vulnology.CWE.ErrorHandlingPolicyModel

namespace VulnologyTests.Proofs.ErrorHandlingPolicyModel

theorem case_7_to_756_attributed_outcome : (
open CWE in ∀ {App C P Call R A : Type} (cfg : J2EEErrorPages App C P) (pages : ErrorPageBehavior Call R P A)
    (componentOf : Call → App) (call : Call), J2EEMissingCustomErrorPage cfg (componentOf call) →
  pages.inScope call → (∃ result page audience, pages.encounteredError call result ∧
    pages.returned call result page audience ∧ (pages.customized page = some false ∨ pages.customized page = some true) ∧
    (pages.customized page = some true → cfg.configured (componentOf call) page)) → MissingCustomErrorPage pages call
) :=
open CWE in fun cfg pages componentOf call weak scope ⟨result,page,audience,occurred,returned,classified,registered⟩ => by
  refine ⟨scope,result,page,audience,occurred,returned,?_⟩
  exact classified.resolve_right (fun custom => weak.2.2.2 ⟨page,registered custom⟩)

theorem case_12_to_756_attributed_outcome : (
open CWE in ∀ {App A Call R P : Type} (cfg : ASPNETCustomErrors App A) (pages : ErrorPageBehavior Call R P A)
    (applicationOf : Call → App) (call : Call), ASPNETMissingCustomErrorPage cfg (applicationOf call) →
  pages.inScope call →
  (∀ audience, cfg.relevant (applicationOf call) audience → cfg.enabled (applicationOf call) audience = some false →
    ∃ result page, pages.encounteredError call result ∧ pages.returned call result page audience ∧
      (pages.customized page = some false ∨ pages.customized page = some true) ∧
      (pages.customized page = some true → cfg.enabled (applicationOf call) audience = some true)) →
  MissingCustomErrorPage pages call
) :=
open CWE in fun cfg pages applicationOf call ⟨_,_,_,audience,relevant,disabled⟩ scope actual => by
  obtain ⟨result,page,occurred,returned,classified,enabled⟩ := actual audience relevant disabled
  refine ⟨scope,result,page,audience,occurred,returned,classified.resolve_right ?_⟩
  intro custom
  have conflict := disabled.symm.trans (enabled custom)
  contradiction

end VulnologyTests.Proofs.ErrorHandlingPolicyModel
