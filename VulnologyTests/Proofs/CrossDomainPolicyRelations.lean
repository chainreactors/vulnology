import Vulnology.CWE.CrossDomainPolicyRelations

namespace VulnologyTests.Proofs.CrossDomainPolicyRelations

theorem cross_domain_policy_to_863 : (
open CWE CWE.CrossDomainPolicy in ∀ {O P D : Type} {m : Model O P D} {o : O} (h : PermissiveCrossDomainPolicy m o) (a : Authorization O) (scope : a.Applies o)
    (checked : ∀ p, m.deployed o p → m.permission p o (m.peer o) = some true → a.check o = some true)
    (prohibited : m.trusted o (m.peer o) = some false → ¬ a.access.intended o), IncorrectAuthorization a o
) :=
@CWE.CrossDomainPolicy.to_863

theorem cross_domain_policy_no_check : (
open CWE CWE.CrossDomainPolicy in ∀ (a : Authorization Unit) (absent : a.check () = none), PermissiveCrossDomainPolicy allowed.model () ∧ ¬ IncorrectAuthorization a ()
) :=
@CWE.CrossDomainPolicy.no_check

theorem cross_domain_policy_to_923 : (
open CWE CWE.CrossDomainPolicy in ∀ {O P D : Type} {m : Model O P D} {o : O} {Channel : Type} (h : PermissiveCrossDomainPolicy m o) (s : EndpointRestriction O Channel D)
    (channel : Channel) (established : s.established o channel) (protectedUse : s.protectedOperation o channel)
    (effective : ∀ p, m.deployed o p → m.permission p o (m.peer o) = some true → s.admits o channel (m.peer o))
    (unintended : m.trusted o (m.peer o) = some false → ¬ s.intended o channel (m.peer o)), ImproperRestrictionOfChannelToIntendedEndpoints s o
) :=
@CWE.CrossDomainPolicy.to_923

theorem cross_domain_policy_no_channel : (
open CWE CWE.CrossDomainPolicy in ∀ {C : Type} (s : EndpointRestriction Unit C String) (absent : ∀ c, ¬ s.established () c), PermissiveCrossDomainPolicy allowed.model () ∧ ¬ ImproperRestrictionOfChannelToIntendedEndpoints s ()
) :=
@CWE.CrossDomainPolicy.no_channel

theorem cross_domain_policy_to_183 : (
open CWE CWE.CrossDomainPolicy in ∀ {O P D : Type} {m : Model O P D} {o : O} (h : PermissiveCrossDomainPolicy m o) (l : InputListProtection O D)
    (applies : l.Applies o) (mode : l.mode = .allow) (key : l.project o = m.peer o)
    (listed : ∀ p, m.deployed o p → m.includes p o (m.peer o) → m.peer o ∈ l.entries)
    (unsafeDomain : m.trusted o (m.peer o) = some false → ¬ l.validation.property o), PermissiveAllowlist l o
) :=
@CWE.CrossDomainPolicy.to_183

theorem cross_domain_policy_independent_list : (
open CWE CWE.CrossDomainPolicy in ∀ (l : InputListProtection Unit String) (deny : l.mode = .deny), PermissiveCrossDomainPolicy allowed.model () ∧ ¬ PermissiveAllowlist l ()
) :=
@CWE.CrossDomainPolicy.independent_list

theorem cross_domain_policy_after_668 : (
open CWE CWE.CrossDomainPolicy in ∀ {O P D : Type} {m : Model O P D} {o : O} {A R B : Type} (h : PermissiveCrossDomainPolicy m o) (s : ControlSphereExposure O D A R B)
    (actor : A) (resource : R) (behavior : B)
    (provided : ∀ p, m.deployed o p → m.permission p o (m.peer o) = some true →
      s.provided o (m.peer o) actor resource behavior)
    (denied : m.trusted o (m.peer o) = some false → s.intended o (m.peer o) actor resource behavior = some false), ExposureOfResourceToWrongSphere s o
) :=
@CWE.CrossDomainPolicy.after_668

theorem cross_domain_policy_no_disclosure : (
open CWE CWE.CrossDomainPolicy in ∀ {A R B : Type} (s : ControlSphereExposure Unit String A R B)
    (absent : ∀ d a r b, ¬ s.provided () d a r b), PermissiveCrossDomainPolicy allowed.model () ∧ ¬ ExposureOfResourceToWrongSphere s ()
) :=
@CWE.CrossDomainPolicy.no_disclosure

end VulnologyTests.Proofs.CrossDomainPolicyRelations
