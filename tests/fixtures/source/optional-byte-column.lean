namespace OptionalByteColumn

abbrev Bytes := List UInt8
abbrev Table := List (Nat × Bytes)

def encode (bytes : Bytes) : Bytes := bytes.map (fun b => ~~~b)

def saveWith {m : Type → Type} [Monad m] (encoder : Bytes → m Bytes)
    (includeValue : Bool) (key : Nat) (input : Bytes) (table : Table) : m Table := do
  if includeValue then
    let value ← encoder input
    pure ((key, value) :: table)
  else pure table

def save (includeValue : Bool) (key : Nat) (input : Bytes) (table : Table) : Table :=
  Id.run (saveWith (pure ∘ encode) includeValue key input table)

def read (table : Table) (key : Nat) : Option Bytes := table.lookup key

end OptionalByteColumn
