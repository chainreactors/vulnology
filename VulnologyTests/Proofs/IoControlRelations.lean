import Vulnology.CWE.IoControlRelations

namespace VulnologyTests.Proofs.IoControlRelations

theorem io_control_independent_position : (
open CWE CWE.IOControl in ImproperIOCTLAddressValidation missing.model () ∧ ¬ ImproperIndexValidation independentIndex ()
) :=
CWE.IOControl.valid_position

theorem io_control_other_api : (
open CWE CWE.IOControl in let a := {exposed with implemented := false}; ExposedDangerousMethodOrFunction a.capability.model APICapability.request ∧ ¬ InsufficientIOCTLAccessControl a.model APICapability.request
) :=
CWE.IOControl.different_entry

theorem io_control_822_after : (
open CWE CWE.IOControl in ∀ {Q S V P : Type} {m : Addresses Q} {q}, ImproperIOCTLAddressValidation m q → ∀ flow : PointerOrigin.Flow Q S V P, (m.supplied q → ∃ s v, flow.received q s v ∧ flow.untrusted q s v ∧ ∃ p k, flow.converted q v p ∧ flow.used q p k) → UntrustedPointerDereference flow q
) :=
CWE.IOControl.dereference_after

theorem io_control_dereference_unobserved : (
open CWE CWE.IOControl in ∀ {S V P : Type} (flow : PointerOrigin.Flow Unit S V P), (∀ p k, ¬ flow.used () p k) → ImproperIOCTLAddressValidation missing.model () ∧ ¬ UntrustedPointerDereference flow ()
) :=
CWE.IOControl.no_use

theorem io_control_781_after : (
open CWE CWE.IOControl in ∀ {R I M A : Type} {api : Interfaces R I M A} {q : APICapability.Request R I M A}, InsufficientIOCTLAccessControl api q → ∀ addresses : Addresses (APICapability.Request R I M A), (api.implements q.run q.api q.method → addresses.implements q) → addresses.transfer q = .neither → addresses.supplied q → ImproperInputValidation addresses.validation q → ImproperIOCTLAddressValidation addresses q
) :=
CWE.IOControl.address_after

end VulnologyTests.Proofs.IoControlRelations
