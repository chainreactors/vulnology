import Vulnology.CWE.ComponentInclusion
import Vulnology.CWE.ComponentTrust
import Vulnology.CWE.SecureDesignPrinciples

namespace CWE.VulnerableDependency

/-- One known issue may cover several disjoint version intervals, backports,
supplier builds and applicability conditions. The host fixes these facts for
the selected product snapshot independently of the inclusion decision. -/
structure Advisory (Build Context : Type) where
  knownAt : Nat → Bool
  affects : Build → Context → Bool

structure Review (Supplier Build Context : Type) where
  use : ComponentInclusion Supplier Build
  thirdParty : Supplier → Bool
  context : Context
  asOf : Nat
  findings : List (Advisory Build Context)

def Review.affected (r : Review S B C) : Bool :=
  r.findings.any fun a => a.knownAt r.asOf && a.affects r.use.component r.context

end CWE.VulnerableDependency

namespace CWE
open VulnerableDependency

/-- CWE-1395. The actual dependency is third party and its exact build is
affected by a known issue in scope at the review time. -/
def DependencyOnVulnerableThirdPartyComponent (r : Review S B C) : Prop :=
  r.use.included ∧ r.thirdParty r.use.supplier = true ∧ r.affected = true

instance (r : Review S B C) [Decidable r.use.included] :
    Decidable (DependencyOnVulnerableThirdPartyComponent r) := by
  unfold DependencyOnVulnerableThirdPartyComponent
  infer_instance

namespace VulnerableDependency

theorem exact_advisory (r : Review S B C) : DependencyOnVulnerableThirdPartyComponent r ↔
    r.use.included ∧ r.thirdParty r.use.supplier = true ∧
      ∃ a ∈ r.findings, a.knownAt r.asOf = true ∧ a.affects r.use.component r.context = true := by
  simp [DependencyOnVulnerableThirdPartyComponent, Review.affected]

theorem first_party {r : Review S B C} (owned : r.thirdParty r.use.supplier = false) :
    ¬ DependencyOnVulnerableThirdPartyComponent r := fun h => Bool.noConfusion (owned.symm.trans h.2.1)

theorem no_dependency {r : Review S B C} (absent : ¬ r.use.included) :
    ¬ DependencyOnVulnerableThirdPartyComponent r := fun h => absent h.1

theorem outside_review {r : Review S B C}
    (clear : ∀ a ∈ r.findings, a.knownAt r.asOf = true → a.affects r.use.component r.context = false) :
    ¬ DependencyOnVulnerableThirdPartyComponent r := by
  intro h
  obtain ⟨_, _, a, member, known, affected⟩ := (exact_advisory r).mp h
  exact Bool.noConfusion ((clear a member known).symm.trans affected)

theorem to_1357 {r : Review S B C} {t : ComponentTrust B E} {e}
    (h : DependencyOnVulnerableThirdPartyComponent r) (use : t.compositeUse r.use.component)
    (expected : t.expects r.use.component e) (criterion : t.sufficient r.use.component e → r.affected = false) :
    RelianceOnInsufficientlyTrustworthyComponent t r.use.component :=
  ⟨use, e, expected, fun enough => Bool.noConfusion ((criterion enough).symm.trans h.2.2)⟩

theorem other_expectation {r : Review S B C} {t : ComponentTrust B E}
    (h : DependencyOnVulnerableThirdPartyComponent r)
    (enough : ∀ e, t.expects r.use.component e → t.sufficient r.use.component e) :
    DependencyOnVulnerableThirdPartyComponent r ∧ ¬ RelianceOnInsufficientlyTrustworthyComponent t r.use.component :=
  ⟨h, sufficient_for_expectations_excludes_1357 enough⟩

theorem to_657 {r : Review S B C} {m : Conventions.Assessment A B F} {rule} {established}
    (finding : DependencyOnVulnerableThirdPartyComponent r) (approved : rule ∈ m.approved) (principle : established rule)
    (inspect : DependencyOnVulnerableThirdPartyComponent r →
      ∃ sites, rule.check m.artifact = .ok sites ∧ r.use.component ∈ sites) :
    ViolationOfSecureDesignPrinciples m established := by
  obtain ⟨sites, checked, member⟩ := inspect finding
  exact (SecureDesign.violation_iff _ _).mpr ⟨rule, approved, principle, sites, checked,
    fun empty => by simp [empty] at member⟩

theorem no_principle {r : Review S B C} {m : Conventions.Assessment A B F} {established}
    (finding : DependencyOnVulnerableThirdPartyComponent r) (absent : ∀ rule ∈ m.approved, ¬ established rule) :
    DependencyOnVulnerableThirdPartyComponent r ∧ ¬ ViolationOfSecureDesignPrinciples m established :=
  ⟨finding, SecureDesign.unestablished_rules m established absent⟩

end VulnerableDependency
end CWE
