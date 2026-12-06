namespace ByteRuns

/-- The wire is a sequence of unsigned count/byte pairs; zero is a valid
count. A final unpaired count is a malformed stream. -/
def decodedSize : List UInt8 → Option Nat
  | [] => some 0
  | [_] => none
  | n :: _ :: rest => (decodedSize rest).map (n.toNat + ·)

inductive Error where | incomplete | outputLimit
  deriving DecidableEq, Repr

/-- Each accepted run debits the same remaining output budget. Output is
published only if the entire stream succeeds. -/
def decode : List UInt8 → Nat → Except Error (List UInt8)
  | [], _ => .ok []
  | [_], _ => .error .incomplete
  | n :: b :: rest, budget =>
    if n.toNat ≤ budget then
      (decode rest (budget - n.toNat)).map (fun tail => List.replicate n.toNat b ++ tail)
    else .error .outputLimit

/-- The output octets, their order and all run lengths are part of the
format. This relation is independent of the decoder's rejection policy. -/
inductive Represents : List UInt8 → List UInt8 → Prop where
  | empty : Represents [] []
  | run {rest tail} (n b : UInt8) (following : Represents rest tail) :
      Represents (n :: b :: rest) (List.replicate n.toNat b ++ tail)

theorem correct : ∀ (wire : List UInt8) (budget : Nat) (size : Nat), decodedSize wire = some size →
    (size ≤ budget → ∃ bytes, decode wire budget = .ok bytes ∧ Represents wire bytes ∧ bytes.length = size) ∧
    (budget < size → decode wire budget = .error .outputLimit)
  | [], budget, size, valid => by
    simp [decodedSize] at valid
    subst size
    exact ⟨fun _ => ⟨[],rfl,.empty,rfl⟩, fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | [_], _, _, valid => by simp [decodedSize] at valid
  | n :: b :: rest, budget, size, valid => by
    cases h : decodedSize rest with
    | none => simp [decodedSize, h] at valid
    | some len =>
      have total : n.toNat + len = size := by simpa [decodedSize, h] using valid
      obtain ⟨fits, over⟩ := correct rest (budget - n.toNat) len h
      constructor
      · intro enough
        have room : n.toNat ≤ budget := by omega
        obtain ⟨tail,decoded,meaning,actual⟩ := fits (by omega)
        refine ⟨_, by simp [decode, room, decoded, Except.map], .run n b meaning, ?_⟩
        simp [actual, total]
      · intro exceeded
        by_cases room : n.toNat ≤ budget
        · simp [decode, room, over (by omega), Except.map]
        · simp [decode, room]

/-- An incomplete pair can be preceded by an over-budget run. Either error
prevents publishing any bytes from the malformed stream. -/
theorem malformed : ∀ (wire : List UInt8) (budget : Nat), decodedSize wire = none →
    ∃ err, decode wire budget = .error err
  | [], _, h => by simp [decodedSize] at h
  | [_], _, _ => ⟨.incomplete, rfl⟩
  | n :: b :: rest, budget, h => by
    have invalid : decodedSize rest = none := by
      cases tail : decodedSize rest with
      | none => rfl
      | some k => simp [decodedSize, tail] at h
    by_cases room : n.toNat ≤ budget
    · obtain ⟨err, stopped⟩ := malformed rest (budget - n.toNat) invalid
      exact ⟨err, by simp [decode, room, stopped, Except.map]⟩
    · exact ⟨.outputLimit, by simp [decode, room]⟩

end ByteRuns
