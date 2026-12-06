import Vulnology.Mod.SourceConventions

namespace CWE.Conventions

variable {Artifact Site Failure : Type}

theorem Rule.violation_iff_successful_nonempty (rule : Rule Artifact Site Failure) (artifact : Artifact) :
    rule.violated artifact ↔ ∃ sites, rule.check artifact = .ok sites ∧ sites ≠ [] := by
  cases checked : rule.check artifact with
  | error reason => simp [Rule.violated, checked, Except.toOption]
  | ok sites => cases sites <;> simp [Rule.violated, checked, Except.toOption]

structure InspectedRule (assessment : Assessment Artifact Site Failure) where
  rule : Rule Artifact Site Failure
  approved : rule ∈ assessment.approved
  sites : List Site
  checked : rule.check assessment.artifact = .ok sites

theorem InspectedRule.violation {assessment : Assessment Artifact Site Failure}
    (report : InspectedRule assessment) (nonempty : report.sites ≠ []) :
    report.rule.violated assessment.artifact :=
  (Rule.violation_iff_successful_nonempty ..).mpr ⟨report.sites, report.checked, nonempty⟩

theorem InspectedRule.convention {assessment : Assessment Artifact Site Failure}
    (report : InspectedRule assessment) (nonempty : report.sites ≠ []) :
    InsufficientAdherenceToConventions assessment :=
  ⟨report.rule, report.approved, rfl, report.violation nonempty⟩

theorem InspectedRule.style {assessment : Assessment Artifact Site Failure}
    (report : InspectedRule assessment) (sourceKind : assessment.kind = .sourceCode)
    (styleFacet : report.rule.facet.isStyle = true) (nonempty : report.sites ≠ []) :
    InappropriateSourceCodeStyle assessment :=
  ⟨sourceKind, report.rule, report.approved, by simpa using styleFacet, report.violation nonempty⟩

theorem Rule.conformance_iff_successful_empty (rule : Rule Artifact Site Failure) (artifact : Artifact) :
    rule.conforms artifact ↔ rule.check artifact = .ok [] := by
  cases checked : rule.check artifact with
  | error reason => simp [Rule.conforms, checked, Except.toOption]
  | ok sites => cases sites <;> simp [Rule.conforms, checked, Except.toOption]

theorem Rule.failed_check_is_neither_violation_nor_conformance
    {rule : Rule Artifact Site Failure} {artifact reason}
    (failed : rule.check artifact = .error reason) :
    ¬ rule.violated artifact ∧ ¬ rule.conforms artifact := by
  simp [Rule.violated, Rule.conforms, failed, Except.toOption]

theorem Assessment.violatesRules_mono {assessment : Assessment Artifact Site Failure}
    {narrow broad : Rule Artifact Site Failure → Prop}
    (included : ∀ rule ∈ assessment.approved, narrow rule → broad rule)
    (wrong : assessment.violatesRules narrow) : assessment.violatesRules broad := by
  rcases wrong with ⟨rule, approved, selected, violated⟩
  exact ⟨rule, approved, included rule approved selected, violated⟩

theorem Assessment.no_selected_rules_excludes_violation {assessment : Assessment Artifact Site Failure}
    {select : Rule Artifact Site Failure → Prop}
    (absent : ∀ rule ∈ assessment.approved, ¬ select rule) : ¬ assessment.violatesRules select := by
  rintro ⟨rule, approved, selected, _⟩
  exact absent rule approved selected

theorem Assessment.conforming_selected_rules_exclude_violation {assessment : Assessment Artifact Site Failure}
    {select : Rule Artifact Site Failure → Prop}
    (conforming : ∀ rule ∈ assessment.approved, select rule → rule.conforms assessment.artifact) :
    ¬ assessment.violatesRules select := by
  rintro ⟨rule, approved, selected, violated⟩
  have checked := (Rule.conformance_iff_successful_empty _ _).mp (conforming rule approved selected)
  simp [Rule.violated, checked, Except.toOption] at violated

end CWE.Conventions
