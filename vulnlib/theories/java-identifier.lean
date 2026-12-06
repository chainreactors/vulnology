namespace JavaSource

def primitives := ["boolean", "byte", "char", "short", "int", "long", "float", "double"]

def identifier (part : List Char) (typeName : Bool) : Bool := Id.run do
  let head :: tail := part | return false
  let start := fun (c : Char) => c.isAlpha || c == '_' || c == '$'
  let name := String.mk part
  let keywords := ["abstract", "assert", "break", "case", "catch", "class", "const", "continue",
    "default", "do", "else", "enum", "extends", "final", "finally", "for", "goto", "if", "implements",
    "import", "instanceof", "interface", "native", "new", "package", "private", "protected", "public",
    "return", "static", "strictfp", "super", "switch", "synchronized", "this", "throw", "throws",
    "transient", "try", "void", "volatile", "while", "true", "false", "null", "_"]
  let restricted := ["var", "yield", "record", "sealed", "permits"]
  return start head && tail.all (fun c => start c || c.isDigit) && !keywords.contains name &&
    !primitives.contains name && !(typeName && restricted.contains name)

end JavaSource
