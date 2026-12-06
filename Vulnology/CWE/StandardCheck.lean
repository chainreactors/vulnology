import Vulnology.Mod.CallerSpecification

namespace CWE.StandardCheck

inductive Kind where
  | algorithm | protocol | technique
  deriving DecidableEq

/-- The design binds the standard and its applicability to the same product,
check and scenario. A completed observation can show either an omitted check
or an implementation result. No observation satisfies neither alternative. -/
structure Model (Context Check Scenario Result Standard : Type) where
  design : SpecifiedBehavior.RequiredModel Context Check Scenario (Option Result) Kind Standard
  securityRelevant : Context → Check → Scenario → Standard → Prop

variable {Context Check Scenario Result Standard : Type}

def Model.behavior (m : Model Context Check Scenario Result Standard) (standard : Standard) :
    SpecifiedBehavior.Model Context Check Scenario (Option Result) :=
  { m.design.behavior standard with
    conforms := fun context check scenario result =>
      result.isSome = true ∧ (m.design.behavior standard).conforms context check scenario result }

/-- Both implementing the required step and honoring the design's allowed
results are obligations. Implementation strategy is otherwise unconstrained. -/
def Model.requirements (m : Model Context Check Scenario Result Standard) :
    SpecifiedBehavior.RequiredModel Context Check Scenario (Option Result) Kind Standard where
  behavior := m.behavior
  required c check s kind standard := m.design.required c check s kind standard ∧ m.securityRelevant c check s standard

end CWE.StandardCheck

namespace CWE

def ImproperlyImplementedSecurityCheckForStandard {C Check S Result Standard : Type}
    (m : StandardCheck.Model C Check S Result Standard) (c : C) : Prop :=
  SpecifiedBehavior.RequiredViolation m.requirements c

namespace StandardCheck

variable {C Check S Result Standard : Type} {m : Model C Check S Result Standard} {c : C}

theorem no_security_check (irrelevant : ∀ check s standard, ¬ m.securityRelevant c check s standard) :
    ¬ ImproperlyImplementedSecurityCheckForStandard m c := by
  apply SpecifiedBehavior.no_requirements_excludes_attribution
  rintro check s k standard ⟨_, relevant⟩
  exact irrelevant check s standard relevant

theorem no_observation (missing : ∀ standard check s actual,
    ¬ (m.design.behavior standard).performs c check s actual) :
    ¬ ImproperlyImplementedSecurityCheckForStandard m c := by
  rintro ⟨_, standard, _, check, s, actual, _, seen, _⟩
  exact missing standard check s actual seen

def Model.caller (m : Model C Check S Result Standard)
    (governs : C → Check → S → CallerSpecification.Origin → Standard → Prop) :
    CallerSpecification.Model C Check S (Option Result) Standard :=
  ⟨m.behavior, governs⟩

theorem caller_violation {governs : C → Check → S → CallerSpecification.Origin → Standard → Prop}
    (governing : ∀ check s kind standard, m.design.required c check s kind standard →
      ∃ origin, governs c check s origin standard)
    (wrong : ImproperlyImplementedSecurityCheckForStandard m c) :
    ImproperFollowingOfSpecificationByCaller (m.caller governs) c := by
  rcases wrong with ⟨kind, standard, inside, check, s, actual, ⟨specified, required, _⟩, seen, contrary⟩
  obtain ⟨origin, rule⟩ := governing check s kind standard required
  exact ⟨origin, standard, inside, check, s, actual, ⟨specified, rule⟩, seen, contrary⟩

end StandardCheck
end CWE
