/-! Security information availability, canonical naming, event logging and log
handling are separate contracts. Actual records are distinct from reports, and
sensitivity is supplied by the existing InformationInsertion model. -/
namespace CWE

inductive SecurityInformationDelivery where
  | record | display | either | both
  deriving DecidableEq

def DeliveredAsRequired (delivery : SecurityInformationDelivery) (recorded displayed : Prop) : Prop :=
  match delivery with
  | .record => recorded
  | .display => displayed
  | .either => recorded ∨ displayed
  | .both => recorded ∧ displayed

theorem absent_channels_fail_required_delivery (delivery : SecurityInformationDelivery) {recorded displayed : Prop}
    (noRecord : ¬ recorded) (noDisplay : ¬ displayed) : ¬ DeliveredAsRequired delivery recorded displayed := by
  cases delivery <;> simp_all [DeliveredAsRequired]

structure SecurityRecordingInformation (Context Information : Type) where
  inScope : Context → Prop
  important : Context → Information → Prop
  requiredDelivery : Context → Information → SecurityInformationDelivery → Prop
  recorded : Context → Information → Prop
  displayed : Context → Information → Prop

structure CanonicalSecurityRecording (Context Record Entity Name : Type) where
  inScope : Context → Prop
  written : Context → Record → Prop
  securityRelevant : Context → Record → Prop
  affected : Context → Record → Entity → Prop
  requiresCanonical : Context → Entity → Prop
  canonical : Context → Entity → Option Name
  resolvesTo : Context → Name → Entity → Prop
  named : Record → Name → Prop

structure SecurityEventLogging (Context Event Information : Type) where
  inScope : Context → Prop
  occurred : Context → Event → Prop
  securityCritical : Context → Event → Prop
  requiredInformation : Context → Event → Information → Prop
  recordedEvent : Context → Event → Prop
  recordedInformation : Context → Event → Information → Prop

structure LogHandling (Context Record : Type) where
  inScope : Context → Prop
  written : Context → Record → Prop
  amount : Context → Nat
  acceptableAmount : Context → Nat → Prop
  processingDifficult : Context → Prop
  recoveryOrForensicsHindered : Context → Prop

variable {Context Information Record Entity Name Event : Type}

/-- CWE-223: independently important security information fails its approved
record/display/either/both delivery contract. Importance covers attack source/nature or action safety. -/
def OmissionOfSecurityRelevantInformation (m : SecurityRecordingInformation Context Information) (context : Context) : Prop :=
  m.inScope context ∧ ∃ information delivery, m.important context information ∧
    m.requiredDelivery context information delivery ∧
    ¬ DeliveredAsRequired delivery (m.recorded context information) (m.displayed context information)

/-- CWE-224: the SAME affected entity is actually recorded under a valid alternate
name instead of its independently bound required canonical name. Unknown names
or unrelated entities do not become aliases merely because labels say so. -/
def ObscuredSecurityInformationByAlternateName
    (m : CanonicalSecurityRecording Context Record Entity Name) (context : Context) : Prop :=
  m.inScope context ∧ ∃ record entity alternate canonical,
    m.written context record ∧ m.securityRelevant context record ∧ m.affected context record entity ∧
    m.requiresCanonical context entity ∧ m.canonical context entity = some canonical ∧
    m.resolvesTo context alternate entity ∧ alternate ≠ canonical ∧
    m.named record alternate ∧ ¬ m.named record canonical

/-- CWE-778 concerns the SAME actual security-critical event: no event record,
or independently important event details unavailable in its actual records. -/
def InsufficientLogging (m : SecurityEventLogging Context Event Information) (context : Context) : Prop :=
  m.inScope context ∧ ∃ event, m.occurred context event ∧ m.securityCritical context event ∧
    (¬ m.recordedEvent context event ∨ ∃ information,
      m.requiredInformation context event information ∧ ¬ m.recordedInformation context event information)

/-- CWE-779 concerns excessive quantity and its processing/recovery/forensics
consequence. Neither sensitivity nor a particular scanner failure is mandatory. -/
def LoggingOfExcessiveData (m : LogHandling Context Record) (context : Context) : Prop :=
  m.inScope context ∧ (∃ record, m.written context record) ∧
    ¬ m.acceptableAmount context (m.amount context) ∧
    (m.processingDifficult context ∨ m.recoveryOrForensicsHindered context)

theorem sufficient_security_information_excludes_223
    {m : SecurityRecordingInformation Context Information} {context}
    (complete : ∀ information delivery, m.important context information → m.requiredDelivery context information delivery →
      DeliveredAsRequired delivery (m.recorded context information) (m.displayed context information)) :
    ¬ OmissionOfSecurityRelevantInformation m context := by
  rintro ⟨_,information,delivery,important,required,missing⟩
  exact missing (complete information delivery important required)

theorem canonical_names_exclude_224
    {m : CanonicalSecurityRecording Context Record Entity Name} {context}
    (complete : ∀ record entity canonical, m.written context record → m.securityRelevant context record →
      m.affected context record entity → m.requiresCanonical context entity →
      m.canonical context entity = some canonical → m.named record canonical) :
    ¬ ObscuredSecurityInformationByAlternateName m context := by
  rintro ⟨_,record,entity,alternate,canonical,written,relevant,affected,required,bound,_,_,_,missing⟩
  exact missing (complete record entity canonical written relevant affected required bound)

theorem complete_security_logging_excludes_778
    {m : SecurityEventLogging Context Event Information} {context}
    (complete : ∀ event, m.occurred context event → m.securityCritical context event →
      m.recordedEvent context event ∧ ∀ information, m.requiredInformation context event information →
        m.recordedInformation context event information) : ¬ InsufficientLogging m context := by
  rintro ⟨_,event,occurred,critical,missing⟩
  obtain ⟨recorded,details⟩ := complete event occurred critical
  rcases missing with absent | ⟨information,required,absent⟩
  · exact absent recorded
  · exact absent (details information required)

theorem acceptable_log_amount_excludes_779 {m : LogHandling Context Record} {context}
    (acceptable : m.acceptableAmount context (m.amount context)) : ¬ LoggingOfExcessiveData m context := by
  rintro ⟨_,_,unacceptable,_⟩
  exact unacceptable acceptable

/-- The catalogue parent relation is not an implication by itself. This bridge
requires actual event/detail attribution, nonempty important details and an
explicit absence of display as a substitute for the required log information. -/
theorem insufficient_logging_implies_omission_under_alignment
    {information : SecurityRecordingInformation Context Information}
    {logging : SecurityEventLogging Context Event Information} {context}
    (scope : information.inScope context)
    (nonempty : ∀ event, logging.occurred context event → logging.securityCritical context event →
      ∃ item, logging.requiredInformation context event item)
    (important : ∀ event item, logging.occurred context event → logging.securityCritical context event →
      logging.requiredInformation context event item → information.important context item)
    (deliveryKnown : ∀ event item, logging.occurred context event → logging.securityCritical context event →
      logging.requiredInformation context event item → ∃ delivery, information.requiredDelivery context item delivery)
    (attributed : ∀ event item, logging.requiredInformation context event item → information.recorded context item →
      logging.recordedInformation context event item)
    (recordExists : ∀ event item, logging.recordedInformation context event item → logging.recordedEvent context event)
    (noDisplay : ∀ event item, logging.occurred context event → logging.securityCritical context event →
      logging.requiredInformation context event item → ¬ information.displayed context item)
    (missing : InsufficientLogging logging context) : OmissionOfSecurityRelevantInformation information context := by
  rcases missing with ⟨_,event,occurred,critical,missing⟩
  rcases missing with noEvent | ⟨item,required,absent⟩
  · obtain ⟨item,required⟩ := nonempty event occurred critical
    obtain ⟨delivery,approved⟩ := deliveryKnown event item occurred critical required
    exact ⟨scope,item,delivery,important event item occurred critical required,approved,
      absent_channels_fail_required_delivery delivery
        (fun recorded => noEvent (recordExists event item (attributed event item required recorded)))
        (noDisplay event item occurred critical required)⟩
  · obtain ⟨delivery,approved⟩ := deliveryKnown event item occurred critical required
    exact ⟨scope,item,delivery,important event item occurred critical required,approved,
      absent_channels_fail_required_delivery delivery (fun recorded => absent (attributed event item required recorded))
        (noDisplay event item occurred critical required)⟩

end CWE
