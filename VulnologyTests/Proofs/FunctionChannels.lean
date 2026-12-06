import Vulnology.CWE.FunctionChannels

namespace VulnologyTests.Proofs.FunctionChannels

theorem case_419_all_required_guarantees : (
open CWE in ∀ {Ch Op T K : Type} {m : FunctionChannels Ch Op T K} {p f}, (∀ t, m.defense.required (p,f) t → m.defense.Covered (p,f) t) → ¬ UnprotectedPrimaryChannel m p f
) :=
by intro Ch Op T K m p f h; exact CWE.FunctionChannels.satisfied_primary h

theorem case_420_equal_or_stronger : (
open CWE in ∀ {Ch Op T K : Type} {m : FunctionChannels Ch Op T K} {p a f}, m.AtMost p a f → ¬ UnprotectedAlternateChannel m p a f
) :=
by intro Ch Op T K m p a f h; exact CWE.FunctionChannels.alternate_at_least_primary h

theorem case_420_ordered_incomparable : (
open CWE in ∀ {Ch Op T K : Type} {m : FunctionChannels Ch Op T K} {p a f}, m.requirement f = .ordered T → ¬ m.AtMost p a f → ¬ m.AtMost a p f → ¬ m.Assessed p a f
) :=
by intro Ch Op T K m p a f h x y; exact CWE.FunctionChannels.ordered_incomparable h x y

theorem case_420_retain_each_missing : (
open CWE in ∀ {Ch Op T K : Type} {m : FunctionChannels Ch Op T K} {p a f t}, m.requirement f = .retainEach T → p ≠ a → m.primary p f → m.alternate a f → m.guarantees p f t → ¬ m.defense.Covered (a,f) t → UnprotectedAlternateChannel m p a f
) :=
by intro Ch Op T K m p a f t r d x y g h; exact CWE.FunctionChannels.retain_each_missing r d x y g h

theorem case_420_reviewed_grade : (
open CWE in ∀ {Ch Op T K : Type} {m : FunctionChannels Ch Op T K} {p a f} (grade : (T → Prop) → Nat) (monotone : ∀ x y, ChannelLevel.retains x y → grade x ≤ grade y), m.requirement f = .graded grade monotone → grade (m.guarantees p f) ≤ grade (m.guarantees a f) → ¬ UnprotectedAlternateChannel m p a f
) :=
by intro Ch Op T K m p a f grade monotone r h; exact CWE.FunctionChannels.graded_sufficient grade monotone r h

theorem case_420_different_functions : (
open CWE in ∀ {Ch Op T K : Type} {m : FunctionChannels Ch Op T K} {p a f}, (¬ m.alternate a f) → ¬ UnprotectedAlternateChannel m p a f
) :=
by intro Ch Op T K m p a f h; exact CWE.FunctionChannels.unrelated_function h

end VulnologyTests.Proofs.FunctionChannels
