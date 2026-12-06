namespace ObservedCall

/-- Run a function with its ordinary operation, retaining the operands for each
completed call in execution order. An uncalled operation leaves an empty trace. -/
def run (operation : I → O) (body : (I → StateM (List I) O) → StateM (List I) R) : R × List I :=
  let record := fun input calls => (operation input, calls ++ [input])
  (body record).run []

end ObservedCall
