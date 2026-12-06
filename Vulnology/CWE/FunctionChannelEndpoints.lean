import Vulnology.CWE.FunctionChannels
import Vulnology.CWE.EndpointRestriction

namespace CWE.FunctionChannels

variable {Ch Op T K O Peer : Type}

/-- A failed duty must permit a wrong peer on the established channel for the
protected operation. Other duties can concern data independent of peer identity. -/
theorem primary_peer (m : FunctionChannels Ch Op T K) (e : EndpointRestriction O Ch Peer) {o p f}
    (weak : UnprotectedPrimaryChannel m p f)
    (established : m.primary p f → e.established o p)
    (protectedOp : m.administration f ∨ m.restricted f → e.protectedOperation o p)
    (peer : ∀ t, ProtectionMechanismFailure m.defense (p,f) t → ∃ x, e.admits o p x ∧ ¬ e.intended o p x) :
    ImproperRestrictionOfChannelToIntendedEndpoints e o := by
  obtain ⟨main, purpose, t, failed⟩ := weak
  exact ⟨p, established main, protectedOp purpose, peer t failed⟩

theorem alternate_peer (m : FunctionChannels Ch Op T K) (e : EndpointRestriction O Ch Peer) {o p a f}
    (weak : UnprotectedAlternateChannel m p a f)
    (established : m.alternate a f → e.established o a) (sensitive : e.protectedOperation o a)
    (peer : ∀ t, m.level f t → m.defense.Covered (p,f) t → ¬ m.defense.Covered (a,f) t →
      ∃ x, e.admits o a x ∧ ¬ e.intended o a x) : ImproperRestrictionOfChannelToIntendedEndpoints e o := by
  obtain ⟨_, _, alternate, _, _, notCovered⟩ := weak
  refine ⟨a, established alternate, sensitive, ?_⟩
  apply Classical.byContradiction
  intro noPeer
  apply notCovered
  apply (m.requirement f).sufficient
  intro t main
  exact ⟨main.1, Classical.byContradiction (fun absent => noPeer (peer t main.1 main.2 absent))⟩

/-- All peers may be intended on both paths despite a missing non-peer guarantee. -/
theorem contained_despite_both :
    ∃ (m : FunctionChannels Bool Unit Bool Bool) (e : EndpointRestriction Unit Bool Unit),
      UnprotectedPrimaryChannel m false () ∧ UnprotectedAlternateChannel m false true () ∧
      ¬ ImproperRestrictionOfChannelToIntendedEndpoints e () := by
  let m : FunctionChannels Bool Unit Bool Bool := ⟨fun c _ => c = false, fun c _ => c = true,
    fun _ => True, fun _ => False, ⟨fun _ _ => True, fun k t => k = t,
      fun k path => k = false ∧ path.1 = false, fun _ _ _ => True⟩, fun _ _ => True, fun _ => .retainEach Bool⟩
  have one : m.defense.Covered (false,()) false := ⟨false, rfl, ⟨rfl,rfl⟩, trivial⟩
  have noneAlt : ∀ t, ¬ m.defense.Covered (true,()) t := by
    rintro t ⟨k, _, ⟨_, impossible⟩, _⟩
    exact Bool.noConfusion impossible
  refine ⟨m, ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => True⟩,
    ⟨rfl, Or.inl trivial, true, trivial, ?_⟩,
    ⟨by decide, rfl, rfl, ⟨false, one⟩, trivial,
      fun enough => noneAlt false (enough false ⟨trivial, one⟩).2⟩, contained_peers_exclude_923 (fun _ _ _ _ _ => trivial)⟩
  rintro ⟨k, named, ⟨kind, _⟩, _⟩
  exact Bool.noConfusion (kind.symm.trans named)

end CWE.FunctionChannels
