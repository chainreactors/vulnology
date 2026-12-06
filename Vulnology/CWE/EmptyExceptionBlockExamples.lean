import Vulnology.CWE.EmptyExceptionBlockSource

namespace CWE.EmptyExceptionBlock.Examples

def empty : ExceptionHandling.Block String Nat := ⟨"inspect", 1, some []⟩
def semicolonOnly : ExceptionHandling.Block String Nat := ⟨"inspect", 2, some [false]⟩
def handles : ExceptionHandling.Block String Nat := ⟨"inspect", 3, some [true]⟩
def unknown : ExceptionHandling.Block String Nat := ⟨"inspect", 4, none⟩
def other : ExceptionHandling.Block String Nat := ⟨"other", 5, some []⟩

end CWE.EmptyExceptionBlock.Examples
