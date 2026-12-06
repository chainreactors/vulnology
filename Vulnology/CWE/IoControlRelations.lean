import Vulnology.CWE.IoControlContract
import Vulnology.CWE.PointerOrigin

namespace CWE.IOControl

/-- CanPrecede CWE-822 requires a separate conversion and an actual use of
the same untrusted operand. Missing address validation alone does not use it. -/
theorem dereference_after {Q S V P : Type} {m : Addresses Q} {q} (h : ImproperIOCTLAddressValidation m q)
    (flow : PointerOrigin.Flow Q S V P) (link : m.supplied q → ∃ source value,
      flow.received q source value ∧ flow.untrusted q source value ∧ ∃ pointer kind,
      flow.converted q value pointer ∧ flow.used q pointer kind) : UntrustedPointerDereference flow q := by
  obtain ⟨s,v,received,untrusted,p,k,converted,used⟩ := link h.2.2.1
  exact ⟨s,v,p,k,received,untrusted,converted,used⟩

theorem no_use {S V P : Type} (flow : PointerOrigin.Flow Unit S V P) (noneUsed : ∀ p k, ¬ flow.used () p k) :
    ImproperIOCTLAddressValidation missing.model () ∧ ¬ UntrustedPointerDereference flow () := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,_,p,k,_,_,_,used⟩
  exact noneUsed p k used

/-- Exposure can precede an address defect only when the same control takes a
caller-supplied address by this transfer method and its required check fails. -/
theorem address_after {R I M A : Type} {api : Interfaces R I M A} {q : APICapability.Request R I M A}
    (h : InsufficientIOCTLAccessControl api q) (addresses : Addresses (APICapability.Request R I M A))
    (binding : api.implements q.run q.api q.method → addresses.implements q)
    (method : addresses.transfer q = .neither) (provided : addresses.supplied q)
    (invalid : ImproperInputValidation addresses.validation q) : ImproperIOCTLAddressValidation addresses q :=
  ⟨binding h.1,method,provided,invalid⟩

def independentIndex : IndexValidation Unit Unit :=
  ⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => some true⟩,fun _ => (),fun _ => 0,fun _ _ => True⟩

theorem valid_position : ImproperIOCTLAddressValidation missing.model () ∧ ¬ ImproperIndexValidation independentIndex () :=
  ⟨by decide,correctValidation_excludes_improperInputValidation ⟨true,rfl,⟨fun _ => trivial,fun _ => rfl⟩⟩⟩

theorem different_entry : let a := {exposed with implemented := false}
    ExposedDangerousMethodOrFunction a.capability.model APICapability.request ∧
      ¬ InsufficientIOCTLAccessControl a.model APICapability.request := by decide

end CWE.IOControl
