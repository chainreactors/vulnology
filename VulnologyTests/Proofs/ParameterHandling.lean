import Vulnology.Mod.ParameterHandling

namespace VulnologyTests.Proofs.ParameterHandling

theorem case_233_to_228_refinement : (
open CWE in ∀ {Input Wire Meaning : Type} {m : ParameterHandling Input Wire Meaning} {input} (h : ImproperParameterHandling m input),
  ImproperSyntacticStructureHandling (m.observed.syntaxHandling m.Defect) input
) :=
@CWE.parameterHandling_implies_improperSyntacticStructureHandling

theorem case_235_to_233_refinement : (
open CWE in ∀ {Input Wire Meaning : Type} {m : ParameterHandling Input Wire Meaning} {input} (h : ImproperExtraParameterHandling m input),
  ImproperParameterHandling m input
) :=
@CWE.extraParameterHandling_implies_improperParameterHandling

theorem case_236_to_233_refinement : (
open CWE in ∀ {Input Wire Meaning : Type} {m : ParameterHandling Input Wire Meaning} {input} (h : ImproperUndefinedParameterHandling m input),
  ImproperParameterHandling m input
) :=
@CWE.undefinedParameterHandling_implies_improperParameterHandling

end VulnologyTests.Proofs.ParameterHandling
