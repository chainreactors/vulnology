import Vulnology.CWE.TechnicalDocumentation

namespace VulnologyTests.Proofs.TechnicalDocumentation

theorem case_1110_to_1059 : (
open CWE CWE.TechnicalDocumentation in ∀ (s : Standard) (c : Corpus), IncompleteDesignDocumentation s c → InsufficientTechnicalDocumentation s c
) :=
fun _ _ h => CWE.TechnicalDocumentation.Standard.hasGap_mono (fun _ _ => rfl) h.2

theorem case_1111_to_1059 : (
open CWE CWE.TechnicalDocumentation in ∀ (s : Standard) (c : Corpus), IncompleteIODocumentation s c → InsufficientTechnicalDocumentation s c
) :=
fun _ _ h => CWE.TechnicalDocumentation.Standard.hasGap_mono (fun _ _ => rfl) h

theorem case_1112_to_1059 : (
open CWE CWE.TechnicalDocumentation in ∀ (s : Standard) (c : Corpus), IncompleteDocumentationOfProgramExecution s c → InsufficientTechnicalDocumentation s c
) :=
fun _ _ h => CWE.TechnicalDocumentation.Standard.hasGap_mono (fun _ _ => rfl) h

theorem case_1118_to_1059 : (
open CWE CWE.TechnicalDocumentation in ∀ (s : Standard) (c : Corpus), InsufficientDocumentationOfErrorHandling s c → InsufficientTechnicalDocumentation s c
) :=
fun _ _ h => CWE.TechnicalDocumentation.Standard.hasGap_mono (fun _ _ => rfl) h

theorem case_1053_absent_required_design : (
open CWE CWE.TechnicalDocumentation in ∀ (std : Standard) (c : Corpus) (r : Requirement),
  std.scope = c.scope → r ∈ std.required → r.area = .design → c.descriptions .design = some [] →
  MissingDocumentationForDesign c → InsufficientTechnicalDocumentation std c
) :=
open CWE CWE.TechnicalDocumentation in fun std c r scope required design descriptions _ =>
  ⟨scope, r, required, rfl, [], design ▸ descriptions, rfl⟩

end VulnologyTests.Proofs.TechnicalDocumentation
