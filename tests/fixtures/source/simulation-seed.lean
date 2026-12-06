namespace SimulationSeed

/-- Local, reproducible simulation. The caller explicitly selects a replay or a lane. -/
inductive Mode where
  | replay (seed : Nat)
  | lanes

structure Launch where
  ordinal : Nat
  lane : Bool
  deriving Inhabited

def start (newGenerator : Nat → α) (mode : Mode) (launch : Launch) : α :=
  match mode with
  | .replay seed => newGenerator seed
  | .lanes => newGenerator (if launch.lane then 1 else 0)

def firstDraw (mode : Mode) (launch : Launch) : Nat :=
  (RandomGen.next (start (fun n => mkStdGen n) mode launch)).1

theorem start_argument (factory : Nat → α) (mode : Mode) (launch : Launch) :
    start factory mode launch = factory (start id mode launch) := by
  cases mode <;> rfl

theorem firstDraw_uses_seed (mode : Mode) (launch : Launch) :
    firstDraw mode launch = (RandomGen.next (mkStdGen (start id mode launch))).1 := by
  rw [firstDraw, start_argument (fun n => mkStdGen n)]

theorem lane_range (v : Nat) : (∃ i, start id .lanes i = v) ↔ v ∈ [0, 1] := by
  constructor
  · rintro ⟨⟨_, lane⟩, rfl⟩
    cases lane <;> simp [start]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · exact ⟨⟨0, false⟩, rfl⟩
    · exact ⟨⟨0, true⟩, rfl⟩

end SimulationSeed
