import Vulnology.Mod.ReentrantCallRuntime

/-! Source transitions reuse the existing exact call/effect interpretation.
Accepted mappings must prove all original universal function refinements. A
fixed source program constant alone proves no semantic equivalence. -/
namespace CWE.ReentrantCallSource

open ReentrantCallRuntime

def concurrent (operation : Machine → Event → Machine) (program : Program) :
    ConcurrentInvocation Machine Event Invocation Function Resource :=
  {ReentrantCallInterpretation.concurrent program with step := RaceExecution.Step operation}

def nested (operation : Machine → Event → Machine) (program : Program) :
    NestedInvocation Machine Event Invocation Function Resource Nat :=
  {ReentrantCallInterpretation.nested program with step := RaceExecution.Step operation}

theorem original_concurrent (program : Program) :
    concurrent (step program) program = ReentrantCallInterpretation.concurrent program := rfl
theorem original_nested (program : Program) :
    nested (step program) program = ReentrantCallInterpretation.nested program := rfl

end CWE.ReentrantCallSource
