def triangleSum : Nat → Nat
  | 0 => 0
  | n + 1 => triangleSum n + (n + 1)

/- A theorem for every natural number, rather than an unrolled finite instance. -/
theorem gauss_sum (n : Nat) : 2 * triangleSum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triangleSum, Nat.mul_add, ih, Nat.succ_eq_add_one, Nat.add_mul]
    omega
