import Vulnology.CWE.ProcessorOptimization

namespace VulnologyTests.Proofs.ProcessorOptimization

theorem case_1037_unfenced_check : (
open CWE CWE.ProcessorOptimization in (⟨true,true,false,true⟩ : Sample).finding
) :=
by decide

theorem case_1037_unreviewed_barrier : (
open CWE CWE.ProcessorOptimization in (⟨true,true,true,false⟩ : Sample).finding
) :=
by decide

theorem case_1037_fenced_check : (
open CWE CWE.ProcessorOptimization in ¬ (⟨true,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_1037_noncritical_check : (
open CWE CWE.ProcessorOptimization in ¬ (⟨true,false,false,true⟩ : Sample).finding
) :=
by decide

theorem case_1037_compiler_elision : (
open CWE CWE.ProcessorOptimization in InsecureAutomatedOptimization compilerElision.model.optimization () ∧ ¬ compilerElision.finding
) :=
CWE.ProcessorOptimization.compiler_elision

theorem case_1037_to_1038 : (
open CWE CWE.ProcessorOptimization in ∀ {Ctx Mech Eff Asm Prot : Type} {m : Model Ctx Mech Eff Asm Prot} {ctx : Ctx}, ProcessorOptimizationOfSecurityCriticalCode m ctx → InsecureAutomatedOptimization m.optimization ctx
) :=
CWE.ProcessorOptimization.to_1038

end VulnologyTests.Proofs.ProcessorOptimization
