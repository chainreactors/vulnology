import Vulnology.Theories.SourceByteSpan

namespace PythonSource

def identifier (s : String) : Bool :=
  SourceByteSpan.identifier s 0 s && !s.toList.contains '$' &&
    !["__builtins__", "__debug__", "False", "None", "True", "and", "as", "assert", "async",
      "await", "break", "class", "continue", "def", "del", "elif", "else", "except", "finally",
      "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not",
      "or", "pass", "raise", "return", "try", "while", "with", "yield"].contains s

end PythonSource
