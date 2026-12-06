import Vulnology.CWE.OperatorApplicationProtocol
import Vulnology.CWE.ControlFlowImplementation

namespace CWE.OperatorApplicationProtocol

def branchPath (actual intended : Primitive) (admitted : Int × Int → Prop) :
    ControlFlowImplementation (Int × Int) Bool Unit where
  calculation := {
    inScope := admitted
    produced := fun operands branch => branch = truth (evaluate actual operands.1 operands.2).2
    correct := fun operands branch => branch = truth (evaluate intended operands.1 operands.2).2
    consumed := fun _ _ _ => False }
  follows := fun _ _ _ => True

theorem uniformSubstitution_implies_incorrectPath {primitive : Primitive} {environment : Environment}
    {state : State} {request : Request} {admitted : Int × Int → Prop}
    (wrong : IncorrectOperator (model (.perform primitive) environment state request) ())
    (inDomain : ∀ right, request.right = some right → admitted (state.cell, right))
    (uniform : ChangesLogic primitive environment.intended → ∀ operands, admitted operands →
      truth (evaluate primitive operands.1 operands.2).2 ≠ truth (evaluate environment.intended operands.1 operands.2).2) :
    AlwaysIncorrectControlFlowImplementation (branchPath primitive environment.intended admitted) := by
  obtain ⟨_, _, _, actual, intended, context, value, ⟨_, right, executed, _⟩, expected, _, changed⟩ := wrong
  simp only [run, right, perform] at executed
  have same := (Event.mk.inj (Result.applied.inj executed)).1
  change intended = environment.intended at expected
  change ChangesLogic actual intended at changed
  rw [← same, expected] at changed
  refine ⟨(), ⟨(state.cell, context.2), _, inDomain _ right, rfl, trivial⟩, ?_⟩
  intro operands branch allowed produced _
  exact fun correct => uniform changed operands allowed (produced.symm.trans correct)

theorem coincidentBranch_excludes_incorrectPath {actual intended : Primitive}
    {admitted : Int × Int → Prop} {operands : Int × Int}
    (allowed : admitted operands)
    (agrees : truth (evaluate actual operands.1 operands.2).2 = truth (evaluate intended operands.1 operands.2).2) :
    ¬ AlwaysIncorrectControlFlowImplementation (branchPath actual intended admitted) := by
  rintro ⟨path, _, wrong⟩
  exact wrong operands _ allowed rfl trivial agrees

end CWE.OperatorApplicationProtocol
