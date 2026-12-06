import VulnologyExamples.FlowComplexityExamples

namespace VulnologyTests.Proofs.FlowComplexityExamples

theorem case_1124_depth_through_transparent_region : (
CWE.LexicalNesting.maximumDepth CWE.FlowComplexityExamples.nested = .ok 3
) :=
rfl

theorem case_1124_depth_exceeds_approved_maximum : (
CWE.ExcessivelyDeepNesting CWE.FlowComplexityExamples.nested 2
) :=
by decide

theorem case_1124_depth_at_approved_maximum : (
¬ CWE.ExcessivelyDeepNesting CWE.FlowComplexityExamples.nested 3
) :=
by decide

theorem case_1124_siblings_are_not_enclosures : (
¬ CWE.ExcessivelyDeepNesting CWE.FlowComplexityExamples.siblings 1
) :=
by decide

theorem case_1124_empty_scope_has_zero_depth : (
CWE.LexicalNesting.maximumDepth ([] : List (CWE.LexicalNesting.Region Nat)) = .ok 0
) :=
rfl

theorem case_1124_preserve_unresolved_parent : (
CWE.LexicalNesting.maximumDepth CWE.FlowComplexityExamples.missingParent = .error (.unresolvedParent 12 11)
) :=
rfl

theorem case_1124_preserve_parent_cycle : (
CWE.LexicalNesting.maximumDepth CWE.FlowComplexityExamples.cyclicNesting = .error (.unresolvedParent 10 11)
) :=
rfl

theorem case_1124_preserve_duplicate_region : (
CWE.LexicalNesting.maximumDepth CWE.FlowComplexityExamples.duplicateRegion = .error (.duplicateSite 12)
) :=
rfl

theorem case_1121_linear_control_flow_score : (
CWE.FlowComplexityExamples.linear.mccabe = .ok 1
) :=
rfl

theorem case_1121_diamond_exceeds_approved_maximum : (
CWE.ExcessiveMcCabeCyclomaticComplexity CWE.FlowComplexityExamples.diamond 1
) :=
by decide

theorem case_1121_diamond_at_approved_maximum : (
¬ CWE.ExcessiveMcCabeCyclomaticComplexity CWE.FlowComplexityExamples.diamond 2
) :=
by decide

theorem case_1121_distinct_parallel_arcs_count : (
CWE.FlowComplexityExamples.parallel.mccabe = .ok 2
) :=
rfl

theorem case_1121_self_loop_counts : (
CWE.FlowComplexityExamples.loop.mccabe = .ok 2
) :=
rfl

theorem case_1121_two_component_score : (
CWE.FlowComplexityExamples.twoComponents.mccabe = .ok 2
) :=
rfl

theorem case_1121_reject_false_uniqueness : (
CWE.FlowComplexityExamples.duplicateArc.mccabe = .error .duplicateArc
) :=
rfl

theorem case_1121_split_cannot_cross_an_arc : (
CWE.FlowComplexityExamples.split.mccabe = .error (.crossedComponents 10)
) :=
rfl

theorem case_1121_fused_requires_a_walk : (
CWE.FlowComplexityExamples.fused.mccabe = .error (.wrongWalkEnd 2 0 2)
) :=
rfl

theorem case_1121_preserve_unknown_endpoint : (
CWE.FlowComplexityExamples.missingBlock.mccabe = .error (.unknownBlock 2)
) :=
rfl

theorem case_1121_preserve_unknown_walk_arc : (
CWE.FlowComplexityExamples.unknownWalk.mccabe = .error (.unknownArc 11)
) :=
rfl

theorem case_1121_no_empty_graph_default : (
CWE.FlowComplexityExamples.emptyGraph.mccabe = .error .emptyGraph
) :=
rfl

theorem case_1120_nesting_refines_quantitative_measure : (
CWE.ExcessivelyDeepNesting CWE.FlowComplexityExamples.nested 2 ↔ CWE.ExcessiveCodeComplexity (CWE.LexicalNesting.maximumDepth (Site := Nat)) (fun (actual limit : Nat) => limit < actual) CWE.FlowComplexityExamples.nested 2
) :=
Iff.rfl

theorem case_1120_graph_refines_quantitative_measure : (
CWE.ExcessiveMcCabeCyclomaticComplexity CWE.FlowComplexityExamples.diamond 1 ↔ CWE.ExcessiveCodeComplexity (CWE.ControlFlowGraph.Graph.mccabe (Block := Nat) (ArcId := Nat)) (fun (actual limit : Int) => limit < actual) CWE.FlowComplexityExamples.diamond 1
) :=
Iff.rfl

theorem case_1120_nesting_exceeds_approved_maximum : (
CWE.ExcessiveCodeComplexity (CWE.LexicalNesting.maximumDepth (Site := Nat)) (fun (actual limit : Nat) => limit < actual) CWE.FlowComplexityExamples.nested 2
) :=
by decide

theorem case_1120_graph_at_approved_maximum : (
CWE.CodeComplexityWithinLimit (CWE.ControlFlowGraph.Graph.mccabe (Block := Nat) (ArcId := Nat)) (fun (actual limit : Int) => limit < actual) CWE.FlowComplexityExamples.diamond 2
) :=
by decide

theorem case_1120_failure_does_not_establish_excess : (
¬ CWE.ExcessiveCodeComplexity (CWE.LexicalNesting.maximumDepth (Site := Nat)) (fun (actual limit : Nat) => limit < actual) CWE.FlowComplexityExamples.missingParent 2
) :=
by decide

theorem case_1120_failure_does_not_establish_compliance : (
¬ CWE.CodeComplexityWithinLimit (CWE.ControlFlowGraph.Graph.mccabe (Block := Nat) (ArcId := Nat)) (fun (actual limit : Int) => limit < actual) CWE.FlowComplexityExamples.split 3
) :=
by decide

theorem case_1120_within_limit_excludes_excess : (
¬ CWE.ExcessiveCodeComplexity (CWE.ControlFlowGraph.Graph.mccabe (Block := Nat) (ArcId := Nat)) (fun (actual limit : Int) => limit < actual) CWE.FlowComplexityExamples.diamond 2
) :=
CWE.complexity_within_limit_excludes_excess (by decide)

end VulnologyTests.Proofs.FlowComplexityExamples
