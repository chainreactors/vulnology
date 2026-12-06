import Vulnology.CWE.AuthenticationFactors

/-! CWE-308, Base. A used authentication algorithm permits a sufficient
combination containing only one factor class in a context requiring more than
one. Extra credentials of that same class do not create another factor. Empty
combinations are missing authentication, distinct from this single-factor case.
The context may also expose stronger paths; a sufficient single-factor fallback
still witnesses the weakness. This is mechanism sufficiency, not evidence that
an external attacker has already authenticated. -/
namespace CWE

variable {Context : Type u} {Factor : Type v} {Kind : Type w}

abbrev SingleFactorAuthentication (m : AuthenticationFactors Context Factor Kind) (context : Context) : Prop :=
  m.inScope context ∧ m.algorithmUsed context ∧ m.multipleRequired context ∧ ∃ basis,
    m.sufficient context basis ∧ ∃ first, first ∈ basis ∧
      ∀ factor, factor ∈ basis → m.kind context factor = m.kind context first

theorem distinctRequiredFactors_excludes_singleFactorAuthentication
    {m : AuthenticationFactors Context Factor Kind} {context}
    (multiple : ∀ basis, m.sufficient context basis → ∃ first second,
      first ∈ basis ∧ second ∈ basis ∧ m.kind context first ≠ m.kind context second) :
    ¬ SingleFactorAuthentication m context := by
  rintro ⟨_, _, _, basis, sufficient, _, _, oneKind⟩
  rcases multiple basis sufficient with ⟨first, second, firstIn, secondIn, different⟩
  exact different ((oneKind first firstIn).trans (oneKind second secondIn).symm)

end CWE
