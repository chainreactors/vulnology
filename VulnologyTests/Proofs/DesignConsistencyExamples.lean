import VulnologyExamples.DesignConsistencyExamples

namespace VulnologyTests.Proofs.DesignConsistencyExamples

theorem case_1068_documented_behavior_contradicted : (
CWE.InconsistencyBetweenImplementationAndDocumentedDesign CWE.DesignConsistency.Examples.documented CWE.DesignConsistency.Examples.differs
) :=
by decide

theorem case_1068_agrees_with_design : (
¬ CWE.InconsistencyBetweenImplementationAndDocumentedDesign CWE.DesignConsistency.Examples.documented CWE.DesignConsistency.Examples.agrees
) :=
by decide

theorem case_1068_other_portion_is_not_evidence : (
¬ CWE.InconsistencyBetweenImplementationAndDocumentedDesign CWE.DesignConsistency.Examples.documented CWE.DesignConsistency.Examples.other
) :=
by decide

theorem case_1068_unknown_is_not_inconsistency : (
¬ CWE.InconsistencyBetweenImplementationAndDocumentedDesign CWE.DesignConsistency.Examples.documented CWE.DesignConsistency.Examples.unknown
) :=
by decide

theorem case_1068_other_aspect_is_not_evidence : (
¬ CWE.InconsistencyBetweenImplementationAndDocumentedDesign CWE.DesignConsistency.Examples.documented CWE.DesignConsistency.Examples.otherAspect
) :=
by decide

theorem case_1068_absent_design_is_not_inconsistency : (
¬ CWE.InconsistencyBetweenImplementationAndDocumentedDesign CWE.DesignConsistency.Examples.absent CWE.DesignConsistency.Examples.differs
) :=
by decide

end VulnologyTests.Proofs.DesignConsistencyExamples
