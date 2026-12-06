namespace RowBuffer

structure Request where
  buffer : Nat
  rows : Nat

/-- Reserve four bytes per row and a four-byte trailer for this buffer. -/
def buildWith {m : Type → Type} [Monad m] (reserve : Nat × Nat → m ByteArray) (r : Request) :
    m ByteArray := reserve (r.buffer, 4 * r.rows + 4)

def zeroed (order : Nat × Nat) : ByteArray := ⟨Array.replicate order.2 0⟩

def build (r : Request) : ByteArray := Id.run (buildWith (pure ∘ zeroed) r)

end RowBuffer
