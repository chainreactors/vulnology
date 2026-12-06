import Vulnology.CWE.SecurityRecordingModel

namespace VulnologyTests.Proofs.SecurityRecordingModel

theorem case_778_required_event_missing : (
CWE.InsufficientLogging (⟨fun _ => True, fun _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ => False, fun _ _ _ => False⟩ : CWE.SecurityEventLogging Unit Unit Unit) ()
) :=
by exact ⟨trivial, (), trivial, trivial, Or.inl id⟩

theorem case_778_complete_event_record : (
¬ CWE.InsufficientLogging (⟨fun _ => True, fun _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ => True, fun _ _ _ => True⟩ : CWE.SecurityEventLogging Unit Unit Unit) ()
) :=
by apply CWE.complete_security_logging_excludes_778; exact fun _ _ _ => ⟨trivial, fun _ _ => trivial⟩

theorem case_778_to_223_refinement : (
open CWE in ∀ {Context Information Event : Type}
  {information : SecurityRecordingInformation Context Information}
  {logging : SecurityEventLogging Context Event Information} {context : Context},
  information.inScope context →
    (∀ (event : Event),
        logging.occurred context event →
          logging.securityCritical context event → ∃ item, logging.requiredInformation context event item) →
      (∀ (event : Event) (item : Information),
          logging.occurred context event →
            logging.securityCritical context event →
              logging.requiredInformation context event item → information.important context item) →
        (∀ (event : Event) (item : Information),
            logging.occurred context event →
              logging.securityCritical context event →
                logging.requiredInformation context event item →
                  ∃ delivery, information.requiredDelivery context item delivery) →
          (∀ (event : Event) (item : Information),
              logging.requiredInformation context event item →
                information.recorded context item → logging.recordedInformation context event item) →
            (∀ (event : Event) (item : Information),
                logging.recordedInformation context event item → logging.recordedEvent context event) →
              (∀ (event : Event) (item : Information),
                  logging.occurred context event →
                    logging.securityCritical context event →
                      logging.requiredInformation context event item → ¬information.displayed context item) →
                InsufficientLogging logging context → OmissionOfSecurityRelevantInformation information context
) :=
@CWE.insufficient_logging_implies_omission_under_alignment

end VulnologyTests.Proofs.SecurityRecordingModel
