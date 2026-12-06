import Vulnology.CWE.ApiCapability
import Vulnology.CWE.CWE1285IndexValidation

namespace CWE.IOControl

inductive Transfer where | buffered | directInput | directOutput | neither
  deriving DecidableEq

inductive Direction where | input | output
  deriving DecidableEq

/-- One input or output address occurrence. Its address policy can account for
the allowed region, extent, operation and caller without choosing a real address. -/
structure Addresses (Q : Type) where
  implements : Q → Prop
  transfer : Q → Transfer
  direction : Q → Direction
  supplied : Q → Prop
  validation : InputValidation Q

structure Interfaces (R I M A : Type) where
  api : APICapability.Model R I M A
  implements : R → I → M → Prop
  restricted : R → I → M → Prop

end CWE.IOControl

namespace CWE
variable {Q R I M A : Type}

def ImproperIOCTLAddressValidation (m : IOControl.Addresses Q) (q : Q) : Prop :=
  m.implements q ∧ m.transfer q = .neither ∧ m.supplied q ∧ ImproperInputValidation m.validation q

def InsufficientIOCTLAccessControl (m : IOControl.Interfaces R I M A) (q : APICapability.Request R I M A) : Prop :=
  m.implements q.run q.api q.method ∧ m.restricted q.run q.api q.method ∧
    m.api.listed q.run q.api q.method ∧ UnauthorizedAccess m.api.access q

namespace IOControl

theorem other_transfer {m : Addresses Q} {q} (other : m.transfer q ≠ .neither) :
    ¬ ImproperIOCTLAddressValidation m q := fun h => other h.2.1

theorem public_function {m : Interfaces R I M A} {q : APICapability.Request R I M A}
    (public : ¬ m.restricted q.run q.api q.method) : ¬ InsufficientIOCTLAccessControl m q :=
  fun h => public h.2.1

theorem to_749 {m : Interfaces R I M A} {q} (h : InsufficientIOCTLAccessControl m q)
    (outside : m.api.outside q.run q.api q.actor)
    (hazard : m.restricted q.run q.api q.method → m.api.dangerous q.run q.method) :
    ExposedDangerousMethodOrFunction m.api q :=
  ⟨h.2.2.1,outside,hazard h.2.1,h.2.2.2⟩

/-- The address is a position in the same target resource only when the two
validators share the decision site and agree on the required property. -/
theorem to_1285 {m : Addresses Q} {q} (h : ImproperIOCTLAddressValidation m q) {Resource : Type}
    (p : IndexValidation Q Resource) (shared : p.site = m.validation.site)
    (property : p.admissible (p.target q) (p.position q) ↔ m.validation.property q) :
    ImproperIndexValidation p q := by
  obtain ⟨_,_,_,applies,wrong⟩ := h
  refine ⟨?_,?_⟩
  · simpa [IndexValidation.validation,InputValidation.Applies,shared] using applies
  · rintro ⟨decision,result,agrees⟩
    exact wrong ⟨decision,shared ▸ result,agrees.trans property⟩

structure AddressObservation where
  implemented : Bool
  transfer : Transfer
  direction : Direction
  supplied : Bool
  valid : Bool
  checked : Option Bool

def AddressObservation.model (a : AddressObservation) : Addresses Unit where
  implements _ := a.implemented = true
  transfer _ := a.transfer
  direction _ := a.direction
  supplied _ := a.supplied = true
  validation := ⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => a.checked⟩,fun _ => a.valid = true⟩

theorem AddressObservation.finding_iff (a : AddressObservation) : ImproperIOCTLAddressValidation a.model () ↔
    a.implemented = true ∧ a.transfer = .neither ∧ a.supplied = true ∧ a.checked ≠ some a.valid := by
  rcases a with ⟨implemented,transfer,direction,supplied,valid,decision⟩
  cases valid <;> rcases decision with (_ | (_ | _)) <;>
    simp [ImproperIOCTLAddressValidation,AddressObservation.model,ImproperInputValidation,InputValidation.Applies,
      InputValidation.Correct,Decision.Correct,Decision.Agrees]

instance (a : AddressObservation) : Decidable (ImproperIOCTLAddressValidation a.model ()) :=
  decidable_of_iff _ a.finding_iff.symm

structure InterfaceObservation where
  capability : APICapability.Observation
  implemented : Bool
  restricted : Bool

def InterfaceObservation.model (a : InterfaceObservation) : Interfaces Unit Unit Unit Unit :=
  ⟨a.capability.model,fun _ _ _ => a.implemented = true,fun _ _ _ => a.restricted = true⟩

theorem InterfaceObservation.finding_iff (a : InterfaceObservation) :
    InsufficientIOCTLAccessControl a.model APICapability.request ↔
      a.implemented = true ∧ a.restricted = true ∧ a.capability.listed = true ∧
        a.capability.permitted = false ∧ a.capability.admitted = true := by
  simp [InsufficientIOCTLAccessControl,InterfaceObservation.model,APICapability.Observation.model,APICapability.request,UnauthorizedAccess]

instance (a : InterfaceObservation) : Decidable (InsufficientIOCTLAccessControl a.model APICapability.request) :=
  decidable_of_iff _ a.finding_iff.symm

def missing : AddressObservation := ⟨true,.neither,.input,true,false,none⟩
def exposed : InterfaceObservation := ⟨APICapability.exposed,true,true⟩

end IOControl
end CWE
