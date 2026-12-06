import Vulnology.CWE.IoControlContract

namespace VulnologyTests.Proofs.IoControlContract

theorem io_control_input_missing : (
open CWE CWE.IOControl in let a := missing; ImproperIOCTLAddressValidation a.model ()
) :=
by decide

theorem io_control_output_missing : (
open CWE CWE.IOControl in let a := {missing with direction := .output}; ImproperIOCTLAddressValidation a.model ()
) :=
by decide

theorem io_control_wrong_accept : (
open CWE CWE.IOControl in let a := {missing with checked := some true}; ImproperIOCTLAddressValidation a.model ()
) :=
by decide

theorem io_control_right_denial : (
open CWE CWE.IOControl in let a := {missing with checked := some false}; ¬ ImproperIOCTLAddressValidation a.model ()
) :=
by decide

theorem io_control_right_accept : (
open CWE CWE.IOControl in let a := {missing with valid := true, checked := some true}; ¬ ImproperIOCTLAddressValidation a.model ()
) :=
by decide

theorem io_control_buffered : (
open CWE CWE.IOControl in let a := {missing with transfer := .buffered}; ¬ ImproperIOCTLAddressValidation a.model ()
) :=
by decide

theorem io_control_direct_input : (
open CWE CWE.IOControl in let a := {missing with transfer := .directInput}; ¬ ImproperIOCTLAddressValidation a.model ()
) :=
by decide

theorem io_control_direct_output : (
open CWE CWE.IOControl in let a := {missing with transfer := .directOutput}; ¬ ImproperIOCTLAddressValidation a.model ()
) :=
by decide

theorem io_control_no_supplied_address : (
open CWE CWE.IOControl in let a := {missing with supplied := false}; ¬ ImproperIOCTLAddressValidation a.model ()
) :=
by decide

theorem io_control_not_implemented : (
open CWE CWE.IOControl in let a := {missing with implemented := false}; ¬ ImproperIOCTLAddressValidation a.model ()
) :=
by decide

theorem io_control_restricted_access : (
open CWE CWE.IOControl in let a := exposed; InsufficientIOCTLAccessControl a.model APICapability.request
) :=
by decide

theorem io_control_public : (
open CWE CWE.IOControl in let a := {exposed with restricted := false}; ¬ InsufficientIOCTLAccessControl a.model APICapability.request
) :=
by decide

theorem io_control_only_listed : (
open CWE CWE.IOControl in let a := {exposed with capability := {exposed.capability with admitted := false}}; ¬ InsufficientIOCTLAccessControl a.model APICapability.request
) :=
by decide

theorem io_control_permitted : (
open CWE CWE.IOControl in let a := {exposed with capability := {exposed.capability with permitted := true}}; ¬ InsufficientIOCTLAccessControl a.model APICapability.request
) :=
by decide

theorem io_control_another_operation : (
open CWE CWE.IOControl in let a := {exposed with implemented := false}; ¬ InsufficientIOCTLAccessControl a.model APICapability.request
) :=
by decide

theorem io_control_unlisted : (
open CWE CWE.IOControl in let a := {exposed with capability := {exposed.capability with listed := false}}; ¬ InsufficientIOCTLAccessControl a.model APICapability.request
) :=
by decide

theorem io_control_insider : (
open CWE CWE.IOControl in let a := {exposed with capability := {exposed.capability with outside := false}}; InsufficientIOCTLAccessControl a.model APICapability.request
) :=
by decide

theorem io_control_781_to_1285 : (
open CWE CWE.IOControl in ∀ {Q : Type} {m : Addresses Q} {q}, ImproperIOCTLAddressValidation m q → ∀ {R : Type} (p : IndexValidation Q R), p.site = m.validation.site → (p.admissible (p.target q) (p.position q) ↔ m.validation.property q) → ImproperIndexValidation p q
) :=
CWE.IOControl.to_1285

theorem io_control_782_to_749 : (
open CWE CWE.IOControl in ∀ {R I M A : Type} {m : Interfaces R I M A} {q}, InsufficientIOCTLAccessControl m q → m.api.outside q.run q.api q.actor → (m.restricted q.run q.api q.method → m.api.dangerous q.run q.method) → ExposedDangerousMethodOrFunction m.api q
) :=
CWE.IOControl.to_749

theorem io_control_buffered_after : (
open CWE CWE.IOControl in let a := {missing with transfer := .buffered}; InsufficientIOCTLAccessControl exposed.model APICapability.request ∧ ¬ ImproperIOCTLAddressValidation a.model ()
) :=
by decide

end VulnologyTests.Proofs.IoControlContract
