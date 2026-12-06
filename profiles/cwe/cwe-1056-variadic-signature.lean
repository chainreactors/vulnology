namespace CWE

/-- A variadic tail may be unbounded or have finitely many admissible sizes.
For a bounded tail, `additional + 1` is the difference between its largest
and smallest admissible sizes. A fixed-size tail is part of a bounded arity. -/
inductive VariadicTail where
  | unbounded
  | bounded (minimum additional : Nat)

/-- Fixed slots include optional/defaulted slots, which do not create an
unbounded tail in the declared call signature. -/
inductive CallableArity where
  | bounded (slots : Nat)
  | variadic (fixedSlots : Nat) (tail : VariadicTail)

def InvokableControlElementWithVariadicParameters : CallableArity → Prop
  | .bounded _ => False
  | .variadic _ _ => True

instance (arity : CallableArity) : Decidable (InvokableControlElementWithVariadicParameters arity) := by
  cases arity <;> unfold InvokableControlElementWithVariadicParameters <;> infer_instance

inductive AritySpan where
  | finite (extra : Nat)
  | unbounded

def CallableArity.span : CallableArity → AritySpan
  | .bounded _ => .finite 0
  | .variadic _ .unbounded => .unbounded
  | .variadic _ (.bounded _ additional) => .finite (additional + 1)

def AritySpan.exceeds : AritySpan → Nat → Prop
  | .finite extra, maximum => maximum < extra
  | .unbounded, _ => True

theorem CallableArity.variadic_iff_positive_span (a : CallableArity) :
    InvokableControlElementWithVariadicParameters a ↔ a.span.exceeds 0 := by
  cases a with
  | bounded _ => simp [InvokableControlElementWithVariadicParameters, span, AritySpan.exceeds]
  | variadic fixed tail => cases tail <;> simp [InvokableControlElementWithVariadicParameters, span, AritySpan.exceeds]

end CWE
