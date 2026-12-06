import Vulnology.Mod.VirtualMembers
import Vulnology.CWE.RuleAssessmentProperties

namespace VulnologyTests.Proofs.VirtualMembers__RuleAssessmentProperties

theorem case_1045_to_1076_approved_convention : (
open CWE in ∀ {C Finding Failure : Type} [DecidableEq C] (a : Conventions.Assessment (VirtualMembers.Model C) Finding Failure)
    (inspected : Conventions.InspectedRule a) (child : C) (parent : C),
  (inspected.sites = [] → ∀ parents ∈ a.artifact.hierarchy.ancestors child, parent ∈ parents → ∀ base ∈ (a.artifact.traitsFor parent).toOption, base.hasVirtualDestructor = true → ∀ traits ∈ (a.artifact.traitsFor child).toOption, traits.declaresVirtualDestructor = true) →
  ChildWithoutOwnVirtualDestructor a.artifact child parent → InsufficientAdherenceToConventions a
) :=
open CWE in fun a inspected child parent clean weak => inspected.convention (fun empty => by
  have conforming := clean empty
  obtain ⟨parents,found,inherited,⟨base,actual,virtual⟩,traits,declared,absent⟩ := weak
  rw [conforming parents found inherited base actual virtual traits declared] at absent
  contradiction)

theorem case_1079_to_1076_approved_convention : (
open CWE in ∀ {C Finding Failure : Type} [DecidableEq C] (a : Conventions.Assessment (VirtualMembers.Model C) Finding Failure)
    (inspected : Conventions.InspectedRule a) (parent : C),
  (inspected.sites = [] → ∀ children ∈ a.artifact.hierarchy.directChildren parent, children ≠ [] → ∀ traits ∈ (a.artifact.traitsFor parent).toOption, traits.hasVirtualDestructor = true) →
  ParentWithoutVirtualDestructor a.artifact parent → InsufficientAdherenceToConventions a
) :=
open CWE in fun a inspected parent clean weak => inspected.convention (fun empty => by
  have conforming := clean empty
  obtain ⟨children,observed,nonempty,traits,known,absent⟩ := weak
  rw [conforming children observed nonempty traits known] at absent
  contradiction)

theorem case_1087_to_1076_approved_convention : (
open CWE in ∀ {C Finding Failure : Type} [DecidableEq C] (a : Conventions.Assessment (VirtualMembers.Model C) Finding Failure)
    (inspected : Conventions.InspectedRule a) (classId : C),
  (inspected.sites = [] → ∀ traits ∈ (a.artifact.traitsFor classId).toOption, traits.hasVirtualFunction = true → traits.hasVirtualDestructor = true) →
  VirtualMethodWithoutVirtualDestructor a.artifact classId → InsufficientAdherenceToConventions a
) :=
open CWE in fun a inspected classId clean weak => inspected.convention (fun empty => by
  have conforming := clean empty
  obtain ⟨_,traits,known,virtual,absent⟩ := weak
  rw [conforming traits known virtual] at absent
  contradiction)

end VulnologyTests.Proofs.VirtualMembers__RuleAssessmentProperties
