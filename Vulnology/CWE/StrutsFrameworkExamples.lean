import Vulnology.CWE.StrutsFrameworkUse

namespace CWE.Struts.FrameworkExamples

def absent : FrameworkUse Unit Bool := ⟨[()],fun _ => []⟩
def alternative : FrameworkUse Unit Bool := ⟨[()],fun _ => [false]⟩
theorem noUse : StrutsValidationFrameworkNotUsed absent := by simp [StrutsValidationFrameworkNotUsed,absent]
theorem noInputSurface : ¬ StrutsValidationFrameworkNotUsed (⟨[], fun _ => []⟩ : FrameworkUse Unit Bool) :=
  fun claimed => claimed.1 rfl
theorem usesAlternative : ¬ StrutsValidationFrameworkNotUsed alternative :=
  framework_call (site := ()) (framework := false) (by decide) (by decide)


/-- A closed application with one Boolean input. The business operation accepts
both values when unchecked. An independent check restricts it to the required one. -/
def required (input : Bool) := input = true
def processes (checked input : Bool) : Prop := checked = false ∨ required input

theorem unchecked_reaches_operation : StrutsValidationFrameworkNotUsed absent ∧
    ∃ input, processes false input ∧ ¬ required input :=
  ⟨noUse,false,Or.inl rfl,Bool.noConfusion⟩

theorem independent_check : StrutsValidationFrameworkNotUsed absent ∧
    ∀ input, processes true input → required input :=
  ⟨noUse,fun _ processed => processed.resolve_left Bool.noConfusion⟩

end CWE.Struts.FrameworkExamples
