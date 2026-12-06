import Vulnology.CWE.CWE1176InefficientCpuComputation

namespace VulnologyTests.Proofs.CWE1176InefficientCpuComputation

theorem case_1176_cheaper : (
open CWE in InefficientCPUComputation (CPUComputation.comparison true true true 10 3) () false
) :=
open CWE in show InefficientCPUComputation (CPUComputation.comparison true true true 10 3) () false from by rw [CPUComputation.comparison_iff]; simp

theorem case_1176_equal : (
open CWE in ¬ InefficientCPUComputation (CPUComputation.comparison true true true 3 3) () false
) :=
open CWE in show ¬ InefficientCPUComputation (CPUComputation.comparison true true true 3 3) () false from by rw [CPUComputation.comparison_iff]; simp

theorem case_1176_unsuitable : (
open CWE in ¬ InefficientCPUComputation (CPUComputation.comparison true true false 10 3) () false
) :=
open CWE in show ¬ InefficientCPUComputation (CPUComputation.comparison true true false 10 3) () false from by rw [CPUComputation.comparison_iff]; simp

theorem case_1176_unavailable : (
open CWE in ¬ InefficientCPUComputation (CPUComputation.comparison true false true 10 3) () false
) :=
open CWE in show ¬ InefficientCPUComputation (CPUComputation.comparison true false true 10 3) () false from by rw [CPUComputation.comparison_iff]; simp

theorem case_1176_unexecuted : (
open CWE in ¬ InefficientCPUComputation (CPUComputation.comparison false true true 10 3) () false
) :=
open CWE in show ¬ InefficientCPUComputation (CPUComputation.comparison false true true 10 3) () false from by rw [CPUComputation.comparison_iff]; simp

end VulnologyTests.Proofs.CWE1176InefficientCpuComputation
