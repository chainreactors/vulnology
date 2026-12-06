import Vulnology.CWE.CaseReferenceUse

namespace VulnologyTests.Proofs.CaseReferenceUse

theorem case_178_to_706_case_match_opens_an_out_of_scope_target : (
open CWE CWE.CaseResourceRuntime in ∀ {program request event intended} (observed : evaluate program request = .ran event),
  ImproperHandlingOfCaseSensitivity (model program request event observed) () → request.name = some event.name →
  equivalent event.target.policy event.name event.target.canonical = false → event.behavior = .opened event.target.identity →
  ¬ intended request event.target.identity → IncorrectlyResolvedReference (referenceResolution program intended) request
) :=
open CWE CWE.CaseResourceRuntime in fun observed wrong supplied different opened outside => caseMismatch_resolvesAndOpensOutside observed wrong supplied different opened outside

end VulnologyTests.Proofs.CaseReferenceUse
