namespace SourceLookup

/-- Directly compiled source. Return the resource key only when the current
ACL permits this actor; no external-language translation is used. -/
def read (grants : Nat → Nat → Bool) (actor key : Nat) : Option Nat :=
  if grants actor key then some key else none

end SourceLookup
