namespace LetterRun

/-- A one-or-more expression over an inclusive range of characters. -/
structure Plus where
  first : Char
  last : Char

def Plus.member (p : Plus) (c : Char) : Bool := p.first ≤ c && c ≤ p.last

/-- Apply one transition per character. An empty word is rejected by the entry point. -/
def Plus.scan (p : Plus) (accepted : Bool) (steps : Nat) : List Char → Bool × Nat
  | [] => (accepted, steps)
  | c :: cs => p.scan (accepted && p.member c) (steps+1) cs

def Plus.fullmatch (p : Plus) (word : List Char) := p.scan (!word.isEmpty) 0 word

theorem Plus.scan_result (p : Plus) (word : List Char) (accepted : Bool) (steps : Nat) :
    p.scan accepted steps word = (accepted && word.all p.member, steps + word.length) := by
  induction word generalizing accepted steps with
  | nil => simp [scan]
  | cons c cs ih =>
    simp [scan, ih, Bool.and_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem Plus.fullmatch_result (p : Plus) (word : List Char) :
    p.fullmatch word = (!word.isEmpty && word.all p.member, word.length) := by
  simp [fullmatch, scan_result]

end LetterRun
