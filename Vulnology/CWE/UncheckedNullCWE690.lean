import Vulnology.CWE.NullPointerModel
import Vulnology.Mod.ReturnValueCheck
import Vulnology.Theories.EventOrder
import Vulnology.CWE.UncheckedNullReturn

/-! CWE-690, Compound, Draft, Chain. A real NULL-on-failure invocation returns
NULL in an actual failing execution, its required check is absent, and THAT
value flows into the later real NULL dereference. It is not arbitrary
conjunction of the StartsWith and resultant weaknesses. -/
namespace CWE

abbrev UncheckedNullReturnDereference
    (m : NullReturnChain Call Site Pointer Moment) (call : Call) (site : Site) : Prop :=
  m.returns.inScope call ∧ m.invoked call ∧ m.canFailWithNull call ∧ m.failed call ∧
    ∃ pointer started used,
      m.returns.returned call = some pointer ∧ m.returns.requiresCheck call pointer ∧
      m.returns.exceptional call pointer ∧ m.returns.check call pointer = none ∧
      m.dereference.inScope site ∧ m.dereference.dereferences site pointer ∧
      m.dereference.expectedValid site pointer ∧ m.dereference.isNull pointer ∧
      m.callAt call started ∧ m.dereferenceAt site used ∧ m.order.before started used ∧
      m.flows call pointer site

theorem uncheckedNullChain_starts_with_same_uncheckedReturn
    {m : NullReturnChain Call Site Pointer Moment} {call site}
    (chain : UncheckedNullReturnDereference m call site) : UncheckedReturnValue m.returns call := by
  rcases chain with ⟨scope, _, _, _, pointer, _, _, returned, required, _, absent, _⟩
  exact ⟨scope, pointer, returned, required, absent⟩

theorem uncheckedNullChain_results_in_same_nullDereference
    {m : NullReturnChain Call Site Pointer Moment} {call site}
    (chain : UncheckedNullReturnDereference m call site) : NullPointerDereference m.dereference site := by
  rcases chain with ⟨_, _, _, _, pointer, _, _, _, _, _, _, scope, actual, expected, null, _⟩
  exact ⟨scope, pointer, actual, expected, null⟩

theorem checkedReturns_exclude_uncheckedNullChain
    {m : NullReturnChain Call Site Pointer Moment} {call site}
    (checked : ∀ pointer, m.returns.returned call = some pointer → m.returns.requiresCheck call pointer →
      m.returns.check call pointer ≠ none) : ¬ UncheckedNullReturnDereference m call site := by
  intro chain
  rcases uncheckedNullChain_starts_with_same_uncheckedReturn chain with ⟨_, pointer, actual, required, absent⟩
  exact checked pointer actual required absent

end CWE
