/-! Static signal-handler code contracts. These describe a product's declared
handler bodies and associations, not signal delivery or an operating system.
Unsafety is positive semantic evidence, never absence of a safety annotation.
`interruptionUnsafe` means the sequence is unsafe under asynchronous
interruption; merely interruptible pure/local code does not satisfy it. -/
namespace CWE

structure SignalHandlerCode (Handler Signal Sequence Function : Type) where
  inScope : Handler → Prop
  defined : Handler → Prop
  contains : Handler → Sequence → Prop
  calls : Sequence → Function → Prop
  nonReentrantFunction : Function → Prop
  nonReentrantSequence : Sequence → Prop
  interruptionUnsafe : Sequence → Prop
  requiresAtMostOnce : Handler → Sequence → Prop
  canRepeat : Handler → Sequence → Prop
  associated : Handler → Signal → Prop

abbrev SignalHandlerCode.AsyncUnsafe
    (m : SignalHandlerCode Handler Signal Sequence Function) (sequence : Sequence) : Prop :=
  m.nonReentrantSequence sequence ∨ m.interruptionUnsafe sequence ∨
    ∃ function, m.calls sequence function ∧ m.nonReentrantFunction function

/-- The official extended description also includes repeated execution of
intended-once code, even without overlap. Repeatability is an independently
approved capability of this handler/sequence, not two observed deliveries. -/
abbrev SignalHandlerCode.AsyncUnsafeAt
    (m : SignalHandlerCode Handler Signal Sequence Function) (handler : Handler)
    (sequence : Sequence) : Prop :=
  m.AsyncUnsafe sequence ∨ (m.requiresAtMostOnce handler sequence ∧ m.canRepeat handler sequence)

end CWE
