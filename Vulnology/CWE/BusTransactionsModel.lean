namespace CWE

structure HardwareControlData (Occurrence : Type u) (Transaction : Type v) (Destination : Type w) where
  inScope : Occurrence → Prop
  hardwareLogic : Occurrence → Prop
  forwarded : Occurrence → Transaction → Destination → Prop
  checkRequired : Occurrence → Transaction → Prop
  checkCompleteAtForward : Occurrence → Transaction → Destination → Prop

variable {Occurrence : Type u} {Transaction : Type v} {Destination : Type w}

/-- CWE-1264, Base, Incomplete. Completion is observed at actual data
propagation, not at final return. An attacker observation, a denied check or
realized confidentiality loss is not needed to establish the weakness. -/
def InsecureControlDataDesynchronization
    (m : HardwareControlData Occurrence Transaction Destination) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ m.hardwareLogic occurrence ∧ ∃ transaction destination,
    m.forwarded occurrence transaction destination ∧ m.checkRequired occurrence transaction ∧
      ¬ m.checkCompleteAtForward occurrence transaction destination

structure SpeculativeWriteRequest (Occurrence : Type u) (Transaction : Type v) (Manager : Type w) where
  inScope : Occurrence → Prop
  multiManager : Occurrence → Prop
  sharedBus : Occurrence → Prop
  onChipInterconnect : Occurrence → Prop
  writeRequest : Occurrence → Transaction → Manager → Prop
  propagated : Occurrence → Transaction → Manager → Prop
  awaitingDataAtPropagation : Occurrence → Transaction → Manager → Prop
  remainingStepsTimelyEnsured : Occurrence → Transaction → Manager → Prop

variable {Manager : Type w}

/-- CWE-1476, Base, Incomplete. Speculation is request propagation assuming
the manager will later supply the data and release the shared bus. This is
distinct from forwarding data before a security check finishes. -/
def UnboundedSpeculativeWriteRequest
    (m : SpeculativeWriteRequest Occurrence Transaction Manager) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ m.multiManager occurrence ∧ m.sharedBus occurrence ∧ m.onChipInterconnect occurrence ∧
    ∃ transaction manager, m.writeRequest occurrence transaction manager ∧
      m.propagated occurrence transaction manager ∧ m.awaitingDataAtPropagation occurrence transaction manager ∧
      ¬ m.remainingStepsTimelyEnsured occurrence transaction manager

end CWE
