namespace SampleAverage

abbrev Sample := Nat × Nat

def quotient (s : Sample) : Nat := s.1 / s.2

def meanWith {m : Type → Type} [Monad m] (divide : Sample → m Nat) (s : Sample) :
    m (Option Nat) := do
  if s.2 = 0 then return none
  return some (← divide s)

/-- The same optional result with the division evaluated before the empty check. -/
def meanAfterWith {m : Type → Type} [Monad m] (divide : Sample → m Nat) (s : Sample) :
    m (Option Nat) := do
  let value ← divide s
  return if s.2 = 0 then none else some value

def mean (s : Sample) : Option Nat := Id.run (meanWith (pure ∘ quotient) s)

end SampleAverage
