namespace CWE

/-- The channel is indexed by its establishment or use in this operation.
An admissible peer is one that can participate under the effective controls
at this occurrence, including constraints below the application. -/
structure EndpointRestriction (Occurrence Channel Peer : Type) where
  established : Occurrence → Channel → Prop
  protectedOperation : Occurrence → Channel → Prop
  admits : Occurrence → Channel → Peer → Prop
  intended : Occurrence → Channel → Peer → Prop

def ImproperRestrictionOfChannelToIntendedEndpoints (m : EndpointRestriction O C P) (o : O) : Prop :=
  ∃ c, m.established o c ∧ m.protectedOperation o c ∧ ∃ p, m.admits o c p ∧ ¬ m.intended o c p

theorem contained_peers_exclude_923 {m : EndpointRestriction O C P} {o : O}
    (contained : ∀ c, m.established o c → m.protectedOperation o c →
      ∀ p, m.admits o c p → m.intended o c p) : ¬ ImproperRestrictionOfChannelToIntendedEndpoints m o := by
  rintro ⟨c, connected, protectedOp, p, possible, wrong⟩
  exact wrong (contained c connected protectedOp p possible)

/-- An intended peer can be observed even when another admissible peer is unintended. -/
theorem expected_peer_does_not_establish_restriction :
    ∃ m : EndpointRestriction Unit Unit Bool, m.admits () () true ∧ m.intended () () true ∧
      ImproperRestrictionOfChannelToIntendedEndpoints m () := by
  let m : EndpointRestriction Unit Unit Bool := ⟨fun _ _ => True, fun _ _ => True,
    fun _ _ _ => True, fun _ _ peer => peer = true⟩
  exact ⟨m, trivial, rfl, (), trivial, trivial, false, trivial, Bool.noConfusion⟩

end CWE
