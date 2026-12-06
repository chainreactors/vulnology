import Vulnology.CWE.DataRepresentation

namespace CWE.PairRepresentation

inductive Layout where | flat | separate | shared
  deriving DecidableEq, BEq

def layouts := [Layout.flat, .separate, .shared]

structure Pair where
  left : Bool
  right : Bool
  deriving DecidableEq, BEq

structure Write where
  right : Bool
  value : Bool
  deriving DecidableEq

def Layout.seed (l : Layout) (p : Pair) := if l = .shared then ⟨p.left,p.left⟩ else p

def Layout.put (l : Layout) (p : Pair) (w : Write) : Pair :=
  if l = .shared then ⟨w.value,w.value⟩
  else if w.right then {p with right := w.value} else {p with left := w.value}

def Layout.readAfter (l : Layout) (p : Pair) (writes : List Write) :=
  writes.foldl l.put (l.seed p)

/-- Equality after every finite write sequence also fixes all intermediate
reads by applying it to the corresponding prefix. -/
def Equivalent (a b : Layout) := ∀ p writes, a.readAfter p writes = b.readAfter p writes

theorem equivalent_iff (a b : Layout) : Equivalent a b ↔ (a = .shared ↔ b = .shared) := by
  constructor
  · intro eqv
    have probe := eqv ⟨false,false⟩ [⟨true,true⟩]
    cases a <;> cases b <;> simp_all [Layout.readAfter,Layout.put,Layout.seed]
  · intro same p writes
    have step : a.put = b.put := by
      funext state write
      simp only [Layout.put, same]
    simp only [Layout.readAfter, Layout.seed, step, same]

instance (a b : Layout) : Decidable (Equivalent a b) :=
  decidable_of_iff _ (equivalent_iff a b).symm

/-- Distinct mutable list objects reachable from the root, including the root.
Two edges into a shared box count that box once. -/
def Layout.containers : Layout → Nat | .flat => 1 | .shared => 2 | .separate => 3

structure Study where
  current : Layout
  alternatives : List Layout

def Study.design (s : Study) : DataRepresentation Layout where
  used l := l = s.current
  available l := l ∈ s.alternatives
  preserves := Equivalent
  simpler x y := x.containers < y.containers
  irrefl x := Nat.lt_irrefl x.containers
  trans := Nat.lt_trans

def Study.violation (s : Study) := ExcessivelyComplexDataRepresentation s.design s.current

theorem Study.violation_iff (s : Study) : s.violation ↔
    ∃ a ∈ s.alternatives, Equivalent s.current a ∧ a.containers < s.current.containers :=
  ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩

instance (s : Study) : Decidable s.violation := decidable_of_iff _ s.violation_iff.symm

end CWE.PairRepresentation
