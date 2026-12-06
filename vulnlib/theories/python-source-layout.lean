namespace PythonSource

/-- Admitted statements contain no literals. Between them only layout and Python
line comments are allowed. Keep the final comment state to reject sites inside a comment. -/
def layout (text : String) : String × Bool :=
  let (chars, comment) := text.toList.foldl (fun (state : List Char × Bool) c =>
    if c == '\n' || c == '\r' then (state.1, false)
    else if c == '#' then (state.1, true)
    else if state.2 || c.isWhitespace then state else (c :: state.1, false)) ([], false)
  (String.mk chars.reverse, comment)

end PythonSource
