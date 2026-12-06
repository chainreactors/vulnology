import Vulnology.CWE.CrossDomainPolicy
import Vulnology.CWE.AuthorizationRules
import Vulnology.CWE.EndpointRestriction
import Vulnology.Mod.InputListProtection
import Vulnology.CWE.ControlSphereModel

namespace CWE.CrossDomainPolicy
variable {O P D : Type} {m : Model O P D} {o : O}

theorem to_863 (h : PermissiveCrossDomainPolicy m o) (a : Authorization O) (scope : a.Applies o)
    (checked : ∀ p, m.deployed o p → m.permission p o (m.peer o) = some true → a.check o = some true)
    (prohibited : m.trusted o (m.peer o) = some false → ¬ a.access.intended o) : IncorrectAuthorization a o := by
  obtain ⟨_,untrusted,p,deployed,_,grant⟩ := h
  exact ⟨scope,true,checked p deployed grant,fun agrees => prohibited untrusted (agrees.mp rfl)⟩

theorem to_923 {Channel : Type} (h : PermissiveCrossDomainPolicy m o) (s : EndpointRestriction O Channel D)
    (channel : Channel) (established : s.established o channel) (protectedUse : s.protectedOperation o channel)
    (effective : ∀ p, m.deployed o p → m.permission p o (m.peer o) = some true → s.admits o channel (m.peer o))
    (unintended : m.trusted o (m.peer o) = some false → ¬ s.intended o channel (m.peer o)) :
    ImproperRestrictionOfChannelToIntendedEndpoints s o := by
  obtain ⟨_,untrusted,p,deployed,_,grant⟩ := h
  exact ⟨channel,established,protectedUse,m.peer o,effective p deployed grant,unintended untrusted⟩

theorem to_183 (h : PermissiveCrossDomainPolicy m o) (l : InputListProtection O D)
    (applies : l.Applies o) (mode : l.mode = .allow) (key : l.project o = m.peer o)
    (listed : ∀ p, m.deployed o p → m.includes p o (m.peer o) → m.peer o ∈ l.entries)
    (unsafeDomain : m.trusted o (m.peer o) = some false → ¬ l.validation.property o) : PermissiveAllowlist l o := by
  obtain ⟨_,untrusted,p,deployed,entry,_⟩ := h
  exact ⟨applies,mode,(by change l.project o ∈ l.entries; rw [key]; exact listed p deployed entry),unsafeDomain untrusted⟩

/-- CanPrecede is a separate actual provision of the protected resource to
the untrusted peer's sphere. A policy grant need not be exercised. -/
theorem after_668 {A R B : Type} (h : PermissiveCrossDomainPolicy m o) (s : ControlSphereExposure O D A R B)
    (actor : A) (resource : R) (behavior : B)
    (provided : ∀ p, m.deployed o p → m.permission p o (m.peer o) = some true →
      s.provided o (m.peer o) actor resource behavior)
    (denied : m.trusted o (m.peer o) = some false → s.intended o (m.peer o) actor resource behavior = some false) :
    ExposureOfResourceToWrongSphere s o := by
  obtain ⟨_,untrusted,p,deployed,_,grant⟩ := h
  exact ⟨m.peer o,actor,resource,behavior,provided p deployed grant,denied untrusted⟩

theorem no_check (a : Authorization Unit) (absent : a.check () = none) :
    PermissiveCrossDomainPolicy allowed.model () ∧ ¬ IncorrectAuthorization a () := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,_,performed,_⟩
  simp [absent] at performed

theorem no_channel {C : Type} (s : EndpointRestriction Unit C String) (absent : ∀ c, ¬ s.established () c) :
    PermissiveCrossDomainPolicy allowed.model () ∧ ¬ ImproperRestrictionOfChannelToIntendedEndpoints s () := by
  refine ⟨by decide,?_⟩
  rintro ⟨c,connected,_⟩
  exact absent c connected

theorem independent_list (l : InputListProtection Unit String) (deny : l.mode = .deny) :
    PermissiveCrossDomainPolicy allowed.model () ∧ ¬ PermissiveAllowlist l () := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,permissive,_⟩
  simp [deny] at permissive

theorem no_disclosure {A R B : Type} (s : ControlSphereExposure Unit String A R B)
    (absent : ∀ d a r b, ¬ s.provided () d a r b) :
    PermissiveCrossDomainPolicy allowed.model () ∧ ¬ ExposureOfResourceToWrongSphere s () := by
  refine ⟨by decide,?_⟩
  rintro ⟨d,a,r,b,provided,_⟩
  exact absent d a r b provided

end CWE.CrossDomainPolicy
