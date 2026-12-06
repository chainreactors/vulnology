import Vulnology.CWE.BeanClassLoader

namespace VulnologyTests.Proofs.BeanClassLoader

theorem case_578_site : (
open CWE CWE.BeanClassLoader in ∀ {S T : Type} [DecidableEq T] (e : Observation S T) (entered : Bool), EJBUseOfClassLoader e (e.spec entered) ↔ e.component = .enterpriseBean ∧ e.operation.loaderUse = true ∧ e.applies = true ∧ e.guideline.prohibits e.operation = true
) :=
@CWE.BeanClassLoader.Observation.violation_iff

theorem case_578_to_695 : (
open CWE CWE.BeanClassLoader in ∀ {S T : Type} [DecidableEq T] {e : Observation S T} {spec : CodeUseSpecification.Model Unit S T}, EJBUseOfClassLoader e spec → e.use ∈ spec.uses → UseOfLowLevelFunctionality spec e.loaderAt
) :=
@CWE.BeanClassLoader.to_695

theorem case_578_without_695 : (
open CWE CWE.BeanClassLoader in let e := current .catalogueQuotation; EJBUseOfClassLoader e (e.spec false) ∧ ¬ UseOfLowLevelFunctionality (e.spec false) e.loaderAt
) :=
CWE.BeanClassLoader.before_entry

theorem case_578_governing_text : (
open CWE CWE.BeanClassLoader in EJBUseOfClassLoader (current .catalogueQuotation) ((current .catalogueQuotation).spec false) ∧ ¬ EJBUseOfClassLoader (current .core40) ((current .core40).spec false)
) :=
CWE.BeanClassLoader.current_rules

theorem case_578_other_clause : (
open CWE CWE.BeanClassLoader in ∀ g : Guideline, g.prohibits .setOutputStream = true ∧ Operation.loaderUse .setOutputStream = false
) :=
fun _ => ⟨rfl,rfl⟩

end VulnologyTests.Proofs.BeanClassLoader
