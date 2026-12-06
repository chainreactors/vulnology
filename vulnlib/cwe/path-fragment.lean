/-! An exact original character span. Interpretation and provenance bindings
belong to the model that consumes the fragment, rather than this value type. -/
namespace CWE

structure PathFragment where
  before : List Char
  value : List Char
  after : List Char
  deriving DecidableEq, BEq

def PathFragment.render (fragment : PathFragment) : String :=
  String.mk (fragment.before ++ fragment.value ++ fragment.after)

theorem PathFragment.value_count_le (f : PathFragment) (c : Char) :
    f.value.count c ≤ f.render.toList.count c := by
  change f.value.count c ≤ (f.before ++ f.value ++ f.after).count c
  rw [List.count_append, List.count_append]
  omega

end CWE
