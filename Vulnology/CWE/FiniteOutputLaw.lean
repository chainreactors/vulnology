import Vulnology.Theories.Material
import Vulnology.CWE.RandomScheme

namespace CWE.FiniteRandomness

variable {V : Type} [DecidableEq V]

/-- Separate elementary input tickets can produce the same output. -/
def mass (value : V) : List (V × Nat) → Nat
  | [] => 0
  | (v, w) :: rest => (if v = value then w else 0) + mass value rest

def support : List (V × Nat) → List V
  | [] => []
  | (v, w) :: rest => if w = 0 then support rest else (support rest).insert v

theorem mem_support (value : V) (tickets : List (V × Nat)) :
    value ∈ support tickets ↔ 0 < mass value tickets := by
  induction tickets with
  | nil => simp [support, mass]
  | cons item rest ih =>
    obtain ⟨v, w⟩ := item
    by_cases z : w = 0 <;> by_cases same : v = value <;>
      simp [support, mass, z, same, Ne.symm, ih, *] <;> omega

theorem support_distinct (tickets : List (V × Nat)) : (support tickets).Nodup := by
  induction tickets with
  | nil => exact List.nodup_nil
  | cons item rest ih =>
    obtain ⟨v, w⟩ := item
    by_cases z : w = 0 <;> by_cases member : v ∈ support rest <;> simp [support, z, member, ih]

structure Law (V : Type) where
  tickets : List (V × Nat)
  nonzero : 0 < (tickets.map Prod.snd).sum

/-- Preserve the weight of each possible execution. The entropy calculation
then combines distinct executions that deliver the same value. -/
def Law.mapValues (d : Law I) (value : I → V) : Law V where
  tickets := d.tickets.map (fun t => (value t.1, t.2))
  nonzero := by simpa [List.map_map, Function.comp_def] using d.nonzero

def Law.space (d : Law V) : ExactRandomSpace V (fun x => 0 < mass x d.tickets) :=
  ⟨support d.tickets, support_distinct _, fun v => mem_support v _⟩

def spaceRule (minimum : Nat) : SpaceRule (Law V) V where
  possible d v := 0 < mass v d.tickets
  enumerate d := some d.space
  minimum := minimum

inductive Metric where | minEntropy | collisionEntropy
  deriving DecidableEq, Lean.FromJson

/-- The concentration ratio is max p(x) or sum p(x)^2. Both entropy
measures are minus log base two of their respective ratio. -/
structure Concentration where
  numerator : Nat
  denominator : Nat

def Law.concentration (d : Law V) (metric : Metric) : Concentration :=
  let weights := d.space.values.map fun v => mass v d.tickets
  let total := (d.tickets.map Prod.snd).sum
  match metric with
  | .minEntropy => ⟨weights.foldr max 0, total⟩
  | .collisionEntropy => ⟨(weights.map (fun w => w*w)).sum, total*total⟩

def Concentration.belowBits (c : Concentration) (bits : Nat) : Prop :=
  c.denominator < c.numerator * 2^bits

instance (c : Concentration) (bits : Nat) : Decidable (c.belowBits bits) :=
  inferInstanceAs (Decidable (c.denominator < c.numerator * 2^bits))

def entropyRule (metric : Metric) (bits : Nat) : EntropyRule (Law V) Concentration Nat where
  measure d := some (d.concentration metric)
  below := Concentration.belowBits
  minimum := bits

theorem entropy_iff (d : Law V) (metric bits) :
    InsufficientEntropy (.observed d) () (entropyRule metric bits) ↔ (d.concentration metric).belowBits bits := by
  simp [InsufficientEntropy, EntropyRule.shortfall, entropyRule]

theorem space_iff (d : Law V) (minimum : Nat) :
    SmallSpaceOfRandomValues (.observed d) () (spaceRule minimum) ↔ d.space.values.length < minimum := by
  simp [SmallSpaceOfRandomValues, SpaceRule.shortfall, spaceRule]

end CWE.FiniteRandomness
