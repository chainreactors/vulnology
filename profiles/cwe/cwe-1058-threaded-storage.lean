namespace CWE

inductive StorableKind where
  | other | staticStorable | member
  deriving DecidableEq

/-- The same callable, storage identity and execution context are used
throughout the assessment. An access alone does not establish ownership. -/
structure CallableStorage (Callable Slot : Type) where
  multithreaded : Callable → Prop
  owns : Callable → Slot → Prop
  kind : Slot → StorableKind
  isFinal : Slot → Bool
  unsafeUse : Callable → Slot → Prop

abbrev UnsafeNonfinalStorableInMultithreadedCallable (m : CallableStorage Callable Slot)
    (callable : Callable) (slot : Slot) : Prop :=
  m.multithreaded callable ∧ m.owns callable slot ∧ m.kind slot ≠ .other ∧
    m.isFinal slot = false ∧ m.unsafeUse callable slot

end CWE
