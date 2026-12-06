namespace LabelValidation

def checkOutput [Monad m] (normalize : α → m α) (valid : α → m Bool) (label : α) : m (Option α) := do
  let output ← normalize label
  if ← valid output then return some output else return none

def checkInput [Monad m] (normalize : α → m α) (valid : α → m Bool) (label : α) : m (Option α) := do
  if ← valid label then return some (← normalize label) else return none

end LabelValidation
