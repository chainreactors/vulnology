import Vulnology.CWE.SearchOrder

namespace CWE.SearchPathSyntax

/-- One intended element in a particular path encoding. The consumer's grammar
supplies the unprotected separator sites and how this spelling contributes to
the effective search order. The location type may include normalized paths. -/
structure Element (Location : Type) where
  intended : Location
  quoted : Bool
  separators : List Nat
  effective : List Location

def Element.split [DecidableEq L] (e : Element L) : Prop :=
  e.quoted = false ∧ e.separators ≠ [] ∧ e.effective ≠ [e.intended]

instance [DecidableEq L] (e : Element L) : Decidable e.split :=
  inferInstanceAs (Decidable (e.quoted = false ∧ e.separators ≠ [] ∧ e.effective ≠ [e.intended]))

def order (fields : List (Element L)) := fields.flatMap Element.effective

end CWE.SearchPathSyntax

namespace CWE

/-- Applies to the search actually used in this occurrence. Selecting a
resource from a parent location is a possible consequence of the split. -/
def UnquotedSearchPathOrElement [DecidableEq L] (search : SearchOrder O C L)
    (o : O) (c : C) (fields : List (SearchPathSyntax.Element L)) : Prop :=
  search.path o c = some (SearchPathSyntax.order fields) ∧ ∃ field ∈ fields, field.split

instance [DecidableEq L] (search : SearchOrder O C L) (o : O) (c : C)
    (fields : List (SearchPathSyntax.Element L)) : Decidable (UnquotedSearchPathOrElement search o c fields) := by
  unfold UnquotedSearchPathOrElement
  infer_instance

theorem SearchPathSyntax.unused {s : SearchOrder O C L} [DecidableEq L] {o c} (absent : s.path o c = none)
    (fields : List (Element L)) : ¬ UnquotedSearchPathOrElement s o c fields :=
  fun h => Option.noConfusion (absent.symm.trans h.1)

end CWE
