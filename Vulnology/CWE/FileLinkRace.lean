import Vulnology.CWE.RaceCWE367
import Vulnology.Theories.ExecutionHistory

namespace CWE

open TransitionSystem.History (Move Valid)

/-- A link identifies an installation. An access through a different link at
the same path cannot witness the use of that installation. -/
structure FileLinkChange (S E N T O L : Type) where
  checkedObject : S → N → T → O → Prop
  replaces : Move S E → N → O → L → Prop
  accessedThrough : Move S E → N → L → O → Prop
  intended : N → T → O → Prop

variable {S E N T O L : Type}

structure FileLinkChange.Occurrence (p : CheckedResourceUse S E N T)
    (f : FileLinkChange S E N T O L) (initial : S) where
  check : Move S E
  install : Move S E
  access : Move S E
  name : N
  ticket : T
  original : O
  target : O
  link : L
  reachable : ∃ events, TransitionSystem.Runs p.step initial events check.before
  checkStep : p.step check.before check.event check.after
  scope : p.inScope name
  status : p.checks check.before check.event check.after name ticket
  held : p.conclusionHolds check.after name ticket
  checked : f.checkedObject check.after name ticket original
  expected : f.intended name ticket original
  between : ∃ history, Valid p.step check.after history access.before ∧ install ∈ history
  replaced : f.replaces install name original link
  accessStep : p.step access.before access.event access.after
  relies : p.reliesOn access.before access.event access.after name ticket
  followed : f.accessedThrough access name link target
  wrong : ¬ f.intended name ticket target

def RaceConditionEnablingLinkFollowing (p : CheckedResourceUse S E N T)
    (f : FileLinkChange S E N T O L) (initial : S) : Prop :=
  Nonempty (f.Occurrence p initial)

namespace FileLinkChange

theorem Occurrence.different_target {p : CheckedResourceUse S E N T} {f : FileLinkChange S E N T O L}
    {s : S} (w : f.Occurrence p s) : w.original ≠ w.target :=
  fun same => w.wrong (same ▸ w.expected)

theorem to_367 {p : CheckedResourceUse S E N T} {f : FileLinkChange S E N T O L} {s : S}
    (bad : RaceConditionEnablingLinkFollowing p f s)
    (binding : ∀ (a : Move S E) n t l o, p.reliesOn a.before a.event a.after n t →
      f.accessedThrough a n l o → ¬ f.intended n t o → ¬ p.conclusionHolds a.before n t) :
    TimeOfCheckUseRace p s := by
  obtain ⟨w⟩ := bad
  obtain ⟨events, start⟩ := w.reachable
  obtain ⟨history, path, _⟩ := w.between
  exact ⟨events, w.check.before, w.check.event, w.check.after, history.map Move.event, w.access.before,
    w.access.event, w.access.after, w.name, w.ticket, start, w.checkStep, w.scope, w.status, w.held,
    TransitionSystem.History.to_runs path, binding _ _ _ _ _ w.relies w.followed w.wrong, w.accessStep, w.relies⟩

theorem no_separate_check {p : CheckedResourceUse S E N T} {f : FileLinkChange S E N T O L}
    (single : ∀ b c a n t, p.step b c a → ¬ p.checks b c a n t) (s : S) :
    ¬ RaceConditionEnablingLinkFollowing p f s :=
  fun ⟨w⟩ => single _ _ _ _ _ w.checkStep w.status

theorem no_replacement {p : CheckedResourceUse S E N T} {f : FileLinkChange S E N T O L}
    (stable : ∀ move n original link, ¬ f.replaces move n original link) (s : S) :
    ¬ RaceConditionEnablingLinkFollowing p f s :=
  fun ⟨w⟩ => stable _ _ _ _ w.replaced

theorem intended_access {p : CheckedResourceUse S E N T} {f : FileLinkChange S E N T O L}
    (bound : ∀ (a : Move S E) n t l o, p.reliesOn a.before a.event a.after n t →
      f.accessedThrough a n l o → f.intended n t o) (s : S) :
    ¬ RaceConditionEnablingLinkFollowing p f s :=
  fun ⟨w⟩ => w.wrong (bound _ _ _ _ _ w.relies w.followed)

end FileLinkChange
end CWE
