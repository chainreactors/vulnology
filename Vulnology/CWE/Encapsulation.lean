import Vulnology.Theories.Material
import Vulnology.CWE.MemberVisibility
import Vulnology.CWE.EncapsulationBoundary

namespace CWE.Encapsulation

structure DataDeclarations (Element : Type) where
  critical : Element → Prop
  requiredPrivate : Element → Prop
  declaredPublic : Element → Prop

end CWE.Encapsulation

namespace CWE

open Encapsulation

def CriticalDataElementDeclaredPublic {Element : Type} (d : DataDeclarations Element) (e : Element) : Prop :=
  d.critical e ∧ d.requiredPrivate e ∧ d.declaredPublic e

end CWE

namespace CWE.Encapsulation

inductive Client where
  | owner | subclass | unrelated
  deriving DecidableEq

def Visibility.admits : Visibility → Client → Bool
  | .publicAccess, _ | _, .owner | .protectedAccess, .subclass => true
  | _, _ => false

/-- The language-level interface admits a client beyond the approved boundary. -/
def Visibility.exceeds (actual allowed : Visibility) : Bool :=
  [Client.subclass, .unrelated].any fun c => actual.admits c && !allowed.admits c

theorem Visibility.exceeds_iff (actual allowed : Visibility) :
    actual.exceeds allowed = true ↔ ∃ c, actual.admits c = true ∧ allowed.admits c = false := by
  simp only [exceeds, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨c, _, h⟩; exact ⟨c, h⟩
  · rintro ⟨c, ha, hd⟩
    refine ⟨c, ?_, ha, hd⟩
    cases c with
    | owner => cases allowed <;> cases hd
    | subclass => simp
    | unrelated => simp

/-- What access to this declaration reveals under the approved interpretation.
An interface-only member reveals no internal detail through this channel. -/
inductive Disclosure where
  | interfaceOnly | representation | implementation
  deriving DecidableEq, Lean.FromJson

def Disclosure.detail (kind : Disclosure) (site : Nat) : Option (Detail Nat Nat) :=
  match kind with
  | .interfaceOnly => none
  | .representation => some (.representation site)
  | .implementation => some (.implementation site)

structure MemberSurface where
  site : Nat
  actual : Visibility
  allowed : Visibility
  disclosure : Disclosure

def MemberSurface.boundary (s : MemberSurface) : Boundary Nat Nat Client where
  mustHide := fun detail client => s.disclosure.detail s.site = some detail ∧ s.allowed.admits client = false
  exposed := fun detail client => s.disclosure.detail s.site = some detail ∧ s.actual.admits client = true

def MemberSurface.violated (s : MemberSurface) : Bool :=
  (s.disclosure.detail s.site).isSome && s.actual.exceeds s.allowed

theorem MemberSurface.violated_iff (s : MemberSurface) :
    s.violated = true ↔ InsufficientEncapsulation s.boundary := by
  simp only [violated, Bool.and_eq_true, Visibility.exceeds_iff]
  constructor
  · rintro ⟨known, c, ha, hd⟩
    obtain ⟨detail, h⟩ := Option.isSome_iff_exists.mp known
    exact ⟨detail, c, ⟨h, hd⟩, h, ha⟩
  · rintro ⟨detail, c, ⟨h, hd⟩, _, ha⟩
    exact ⟨Option.isSome_iff_exists.mpr ⟨detail, h⟩, c, ha, hd⟩

structure DataDeclaration where
  site : Nat
  actual : Visibility
  critical : Bool
  required : Visibility

def DataDeclaration.model (d : DataDeclaration) : DataDeclarations Nat where
  critical := fun site => site = d.site ∧ d.critical = true
  requiredPrivate := fun site => site = d.site ∧ d.required = .privateAccess
  declaredPublic := fun site => site = d.site ∧ d.actual = .publicAccess

def DataDeclaration.violated (d : DataDeclaration) : Bool :=
  d.critical && decide (d.required = .privateAccess) && decide (d.actual = .publicAccess)

theorem DataDeclaration.violated_iff (d : DataDeclaration) :
    d.violated = true ↔ CriticalDataElementDeclaredPublic d.model d.site := by
  simp [violated, CriticalDataElementDeclaredPublic, model, and_assoc]

/-- The CWE-1061 view applies when the same declaration exposes an internal
detail and its encapsulation contract also requires the private boundary. -/
theorem DataDeclaration.revealed_private_detail {d : DataDeclaration} {kind : Disclosure}
    (criticalPublic : CriticalDataElementDeclaredPublic d.model d.site) (detail : kind ≠ .interfaceOnly) :
    InsufficientEncapsulation (MemberSurface.mk d.site d.actual .privateAccess kind).boundary := by
  apply MemberSurface.violated_iff _ |>.mp
  have publicAccess : d.actual = .publicAccess := criticalPublic.2.2.2
  cases kind <;> simp_all [MemberSurface.violated, Disclosure.detail, Visibility.exceeds, Visibility.admits]

end CWE.Encapsulation
