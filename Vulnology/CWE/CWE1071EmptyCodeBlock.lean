namespace CWE

/-- A real source block is empty when no statement in it contains code.
A missing block or unknown statement classification is not an empty block. -/
def EmptyCodeBlock (containsCode : Option (List Bool)) : Prop :=
  ∃ statements ∈ containsCode, statements.all (· == false) = true

instance (containsCode : Option (List Bool)) : Decidable (EmptyCodeBlock containsCode) := by
  unfold EmptyCodeBlock
  infer_instance

/-- A source-owned block at one site. An unknown statement inventory cannot
establish emptiness. Each specialization selects the appropriate block kind. -/
structure CallableCodeBlock (Callable Site : Type) where
  callable : Callable
  site : Site
  containsCode : Option (List Bool)

def CallableCodeBlock.emptyIn {Callable Site : Type} (owner : Callable)
    (blocks : List (CallableCodeBlock Callable Site)) : Prop :=
  ∃ block ∈ blocks, block.callable = owner ∧ EmptyCodeBlock block.containsCode

instance {Callable Site : Type} [DecidableEq Callable] (owner : Callable)
    (blocks : List (CallableCodeBlock Callable Site)) : Decidable (CallableCodeBlock.emptyIn owner blocks) := by
  unfold CallableCodeBlock.emptyIn
  infer_instance

/-- A complete parser can equivalently supply the number of code statements. -/
def EmptyCodeBlockFromCount (count : Nat) : Prop := count = 0

instance (count : Nat) : Decidable (EmptyCodeBlockFromCount count) := by
  unfold EmptyCodeBlockFromCount
  infer_instance

theorem empty_code_block_iff_zero_code_statements (statements : List Bool) :
    EmptyCodeBlock (some statements) ↔ EmptyCodeBlockFromCount (statements.count true) := by
  unfold EmptyCodeBlock EmptyCodeBlockFromCount
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  induction statements with
  | nil => simp
  | cons first rest ih => cases first <;> simp_all [List.count_cons]

end CWE
