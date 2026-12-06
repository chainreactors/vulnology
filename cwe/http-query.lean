namespace CWE

/-- One processing occurrence. The query-content relation can describe
information in any representation, independently of the method or recipient. -/
structure HttpQuery (Method Information : Type) where
  processedMethod : Option Method
  inQuery : Information → Prop
  sensitive : Information → Prop

abbrev UseOfHttpRequestWithSensitiveQueryString {M I : Type} (m : HttpQuery M I) : Prop :=
  m.processedMethod.isSome = true ∧ ∃ i, m.inQuery i ∧ m.sensitive i

namespace HttpQuery

/-- The extraction boundary supplies the complete information units of its
query representation and a sensitivity decision for each one. -/
structure Receipt (Method Information : Type) where
  method : Option Method
  units : List Information
  sensitive : List Information

abbrev Receipt.model {M I : Type} (r : Receipt M I) : HttpQuery M I where
  processedMethod := r.method
  inQuery unit := unit ∈ r.units
  sensitive unit := unit ∈ r.sensitive

def Receipt.hasSensitiveQuery {M I : Type} [DecidableEq I] (r : Receipt M I) :=
  r.method.isSome && r.units.any (fun i => decide (i ∈ r.sensitive))

theorem Receipt.correct {M I : Type} [DecidableEq I] (r : Receipt M I) :
    r.hasSensitiveQuery = true ↔ UseOfHttpRequestWithSensitiveQueryString r.model := by
  simp [Receipt.hasSensitiveQuery, UseOfHttpRequestWithSensitiveQueryString, Receipt.model, List.any_eq_true]

theorem method_independent {M N I : Type} (m : M) (n : N) (units sensitive : List I) :
    UseOfHttpRequestWithSensitiveQueryString (Receipt.mk (some m) units sensitive).model ↔
      UseOfHttpRequestWithSensitiveQueryString (Receipt.mk (some n) units sensitive).model := Iff.rfl

theorem processing_required {M I : Type} (units sensitive : List I) :
    ¬ UseOfHttpRequestWithSensitiveQueryString (Receipt.mk (none : Option M) units sensitive).model := by
  simp [UseOfHttpRequestWithSensitiveQueryString, Receipt.model]

end HttpQuery
end CWE
