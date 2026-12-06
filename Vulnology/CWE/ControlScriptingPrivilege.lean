import Vulnology.CWE.ControlScripting
import Vulnology.CWE.PrivilegeDefinitionModel

namespace CWE.ControlScripting
variable {R C I A P K : Type}

/-- The classification contributes to this privilege only when the actual host
resolves the same designation into a grant. Ambient access and the intended
capability of a proper recipient are checked separately. -/
theorem to_267 {m : Designations R C I} {r c} (h : UnsafeActiveXControlMarkedSafeForScripting m r c)
    {p : PrivilegeDefinition A P K} {actor : A} {privilege : P} {capability : K}
    (scope : p.inScope actor) (proper : p.properRecipient actor privilege)
    (host : ∀ target, m.applies r c target → m.markedSafeForScripting r c target →
      p.allows actor (p.With actor privilege) capability)
    (newAccess : ¬ p.allows actor (p.background actor) capability)
    (unintended : ¬ p.intended actor (p.With actor privilege) capability) (danger : ¬ p.safe actor capability) :
    UnsafePrivilegeDefinition p actor := by
  obtain ⟨_,_,_,target,applies,designation⟩ := h
  exact ⟨scope,privilege,capability,proper,host target applies designation,newAccess,unintended,danger⟩

theorem independent_sound_policy (p : PrivilegeDefinition A P K) (actor : A) (sound : p.Sound) :
    UnsafeActiveXControlMarkedSafeForScripting marked.model () () ∧ ¬ UnsafePrivilegeDefinition p actor :=
  ⟨by decide,soundPrivilegeDefinition_excludes_unsafePrivilege sound actor⟩

end CWE.ControlScripting
