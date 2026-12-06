import Vulnology.CWE.UncheckedNullModel

namespace VulnologyTests.Proofs.UncheckedNullModel

theorem case_690_to_252_refinement : (
open CWE in ∀ {Call : Type} {Site : Type} {Pointer : Type}
  {Moment : Type} {m : NullReturnChain Call Site Pointer Moment} {call : Call} {site : Site},
  UncheckedNullReturnDereference m call site → UncheckedReturnValue m.returns call
) :=
@CWE.uncheckedNullChain_starts_with_same_uncheckedReturn

end VulnologyTests.Proofs.UncheckedNullModel
