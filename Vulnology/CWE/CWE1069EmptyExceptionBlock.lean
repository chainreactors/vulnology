import Vulnology.CWE.CWE1071EmptyCodeBlock

namespace CWE

/-- The inventory contains only exception-handling blocks of the selected source. -/
abbrev ExceptionHandling.Block := CallableCodeBlock

def EmptyExceptionBlock {Callable Site : Type} (callable : Callable)
    (handlers : List (ExceptionHandling.Block Callable Site)) : Prop := CallableCodeBlock.emptyIn callable handlers

instance {Callable Site : Type} [DecidableEq Callable] (callable : Callable)
    (handlers : List (ExceptionHandling.Block Callable Site)) : Decidable (EmptyExceptionBlock callable handlers) :=
  inferInstanceAs (Decidable (CallableCodeBlock.emptyIn callable handlers))

end CWE
