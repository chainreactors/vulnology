import Vulnology.CWE.ErrorMessageProvenanceModel

namespace VulnologyTests.Proofs.ErrorMessageProvenanceModel

theorem case_210_to_209_refinement : (
open CWE in ∀ {Occurrence Artifact Information Operation Condition : Type}
  {m : ErrorMessageProvenance Occurrence Artifact Information Operation Condition} {occurrence : Occurrence},
  SelfGeneratedSensitiveError m occurrence → SensitiveErrorMessage m.insertion occurrence
) :=
@CWE.self_generated_implies_209

theorem case_211_to_209_refinement : (
open CWE in ∀ {Occurrence Artifact Information Operation Condition : Type}
  {m : ErrorMessageProvenance Occurrence Artifact Information Operation Condition} {occurrence : Occurrence},
  ExternallyGeneratedSensitiveError m occurrence → SensitiveErrorMessage m.insertion occurrence
) :=
@CWE.externally_generated_implies_209

end VulnologyTests.Proofs.ErrorMessageProvenanceModel
