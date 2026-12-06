/-! A pure identity-establishment result shared by executable protocols.
A performed check and the identity actually established are separate outputs. -/
namespace CWE

structure AuthenticationOutcome (Identity : Type u) where
  check : Option Bool
  established : Option Identity
  deriving DecidableEq

def AuthenticationOutcome.gated (claim : Option Identity) (check : Option Bool) : AuthenticationOutcome Identity :=
  ⟨check, if check = some true then claim else none⟩

theorem AuthenticationOutcome.gated_enforces (claim : Option Identity) (check : Option Bool) (identity : Identity)
    (established : (gated claim check).established = some identity) : check = some true := by
  by_cases accepted : check = some true
  · exact accepted
  · simp [gated, accepted] at established

end CWE
