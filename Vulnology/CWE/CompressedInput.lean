namespace CWE

/-- The sizes describe what the compressed representation denotes. A product
can reject it before materializing a single byte of that output. -/
structure ExpansionSize where
  encoded : Nat
  decoded : Nat
  deriving DecidableEq

structure CompressionReview where
  highRatio : ExpansionSize → Prop
  largeOutput : Nat → Prop

/-- The ratio threshold is expressed in decoded units per encoded unit.
Both comparisons are strict. A zero-length encoding needs its own format
semantics to define a ratio. -/
def CompressionReview.whole (multiple ceiling : Nat) : CompressionReview :=
  ⟨fun s => 0 < s.encoded ∧ multiple * s.encoded < s.decoded, fun n => ceiling < n⟩

structure CompressedIntake (Input Outcome : Type) where
  denotes : Input → ExpansionSize → Prop
  handling : Input → Outcome → Prop
  conforms : Input → ExpansionSize → Outcome → Prop

/-- Outcomes include an observed failure to handle the input, explicit
rejection, partial output and resource usage when relevant to the policy. -/
def CompressedIntake.mishandled (m : CompressedIntake I O) (p : CompressionReview)
    (i : I) (s : ExpansionSize) (o : O) : Prop :=
  m.denotes i s ∧ p.highRatio s ∧ p.largeOutput s.decoded ∧ m.handling i o ∧ ¬ m.conforms i s o

def ImproperHandlingOfHighlyCompressedData (m : CompressedIntake I O) (p : CompressionReview) : Prop :=
  ∃ i s o, m.mishandled p i s o

theorem CompressedIntake.controlled {m : CompressedIntake I O} {p : CompressionReview}
    (safe : ∀ i s o, m.denotes i s → p.highRatio s → p.largeOutput s.decoded →
      m.handling i o → m.conforms i s o) : ¬ ImproperHandlingOfHighlyCompressedData m p := by
  rintro ⟨i,s,o,valid,ratio,large,ran,bad⟩
  exact bad (safe i s o valid ratio large ran)

end CWE
