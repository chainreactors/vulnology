namespace CWE

/-- Facts about one actual compilation and the same source protection. Changing
syntax while preserving the protection is not `altersProtection`. Compiler
provenance, security intent and the observed change are separate obligations. -/
structure CompilerOptimization (Build Mechanism : Type) where
  compiled : Build → Prop
  optimizes : Build → Prop
  protection : Build → Mechanism → Prop
  altersProtection : Build → Mechanism → Prop

def CompilerOptimization.changedProtection (m : CompilerOptimization Build Mechanism)
    (build : Build) (mechanism : Mechanism) : Prop :=
  m.compiled build ∧ m.optimizes build ∧ m.protection build mechanism ∧
    m.altersProtection build mechanism

/-- A buffer-clear specialization keeps the parent's actual compilation and
mechanism identity. The three additional facts concern the same memory and
the same execution boundary, not unrelated source and target snapshots. -/
structure BufferClearOptimization (Build Mechanism : Type)
    extends CompilerOptimization Build Mechanism where
  sourceClearsSensitive : Build → Mechanism → Prop
  unreadAfterClear : Build → Mechanism → Prop
  targetLeavesUntouched : Build → Mechanism → Prop

end CWE
