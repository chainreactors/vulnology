import Vulnology.CWE.PartialString
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.CWE.Decision
import Vulnology.CWE.PartialStringRuntime

namespace CWE.PartialStringRuntime

theorem scan_nonzero (left right operator) (enabled : operator ≠ Operator.limit 0) :
    scan left right operator =
      match left, right with
      | a :: rest, b :: remaining =>
          if a = b then ⟨0, some a, some b⟩ :: (scan rest remaining operator.next).map Inspection.shift
          else [⟨0, some a, some b⟩]
      | _, _ => [⟨0, left.head?, right.head?⟩] := by
  cases operator with
  | full => cases left <;> cases right <;> simp [scan]
  | limit count => cases count with
      | zero => exact False.elim (enabled rfl)
      | succ count => cases left <;> cases right <;> simp [scan]

theorem every_inspection_has_real_operands (left right operator) :
    ∀ check ∈ scan left right operator,
      check.left = left[check.position]? ∧ check.right = right[check.position]? := by
  induction left generalizing right operator with
  | nil =>
      intro check present
      by_cases stopped : operator = .limit 0
      · simp [stopped, scan] at present
      · rw [scan_nonzero _ _ _ stopped] at present
        simp only [List.mem_singleton] at present
        subst check
        cases right <;> simp
  | cons byte rest induction =>
      intro check present
      by_cases stopped : operator = .limit 0
      · simp [stopped, scan] at present
      · rw [scan_nonzero _ _ _ stopped] at present
        cases right with
        | nil =>
            simp only [List.mem_singleton] at present
            subst check
            exact ⟨rfl, rfl⟩
        | cons other remaining =>
            by_cases equal : byte = other
            · simp only [equal, ↓reduceIte, List.mem_cons, List.mem_map] at present
              rcases present with rfl | ⟨prior, member, rfl⟩
              · simp [equal]
              · simpa [Inspection.shift] using induction remaining operator.next prior member
            · simp only [equal, ↓reduceIte, List.mem_singleton] at present
              subst check
              exact ⟨rfl, rfl⟩

theorem limited_scan_respects_actual_limit (left right count) :
    (scan left right (.limit count)).length ≤ count := by
  induction left generalizing right count with
  | nil => cases count <;> simp [scan]
  | cons byte rest induction =>
      cases count with
      | zero => simp [scan]
      | succ count =>
          cases right with
          | nil => simp [scan]
          | cons other remaining =>
              by_cases equal : byte = other
              · simpa [scan, equal, Operator.next] using Nat.succ_le_succ (induction remaining count)
              · simp [scan, equal]

theorem full_scan_covers_or_mismatches (left right : Bytes) :
    mismatch (scan left right .full) ∨
      ∀ position, position ≤ left.length ∨ position ≤ right.length →
        ∃ check ∈ scan left right .full, check.position = position := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil =>
          right
          intro position required
          have zero : position = 0 := by simpa using required
          subst position
          exact ⟨⟨0, none, none⟩, by simp [scan], rfl⟩
      | cons byte rest =>
          exact Or.inl ⟨⟨0, none, some byte⟩, by simp [scan], by simp⟩
  | cons byte rest induction =>
      cases right with
      | nil => exact Or.inl ⟨⟨0, some byte, none⟩, by simp [scan], by simp⟩
      | cons other remaining =>
          by_cases equal : byte = other
          · subst other
            rcases induction remaining with unequal | complete
            · obtain ⟨check, present, unequal⟩ := unequal
              exact Or.inl ⟨check.shift, by
                simp [scan, Operator.next, List.mem_map]
                exact Or.inr ⟨check, present, rfl⟩, unequal⟩
            · right
              intro position required
              cases position with
              | zero => exact ⟨⟨0, some byte, some byte⟩, by simp [scan], rfl⟩
              | succ position =>
                  obtain ⟨check, present, same⟩ := complete position (by simpa using required)
                  exact ⟨check.shift, by
                    simp [scan, Operator.next, List.mem_map]
                    exact Or.inr ⟨check, present, rfl⟩, by simp [Inspection.shift, same]⟩
          · exact Or.inl ⟨⟨0, some byte, some other⟩, by simp [scan, equal], by simpa using equal⟩

theorem identical_scan_has_no_mismatch (bytes : Bytes) (operator : Operator) :
    ¬ mismatch (scan bytes bytes operator) := by
  induction bytes generalizing operator with
  | nil => cases operator with
      | full => simp [mismatch, scan]
      | limit count => cases count <;> simp [mismatch, scan]
  | cons byte rest induction =>
      have smaller := induction operator.next
      cases operator with
      | full => simpa [mismatch, scan, Operator.next, List.mem_map, Inspection.shift] using smaller
      | limit count => cases count with
          | zero => simp [mismatch, scan]
          | succ count => simpa [mismatch, scan, Operator.next, List.mem_map, Inspection.shift] using smaller

theorem actual_mismatch_proves_distinct {left right operator}
    (actual : mismatch (scan left right operator)) : left ≠ right := by
  rintro rfl
  exact identical_scan_has_no_mismatch left operator actual

/-- A compared event is the actual scanner output over the independently
projected entities, with the chosen operator and a decision consuming checks. -/
theorem event_shape {program request event}
    (actual : evaluate program request = .compared event) :
    program.operation = .compare (some event.operator) ∧
      event.checks = scan event.left event.right event.operator ∧
      event.result = event.checks.all Inspection.equal ∧
      event.reported = report program.reporting event.left event.right event.checks := by
  cases left : request.left with
  | none => simp [evaluate, left] at actual
  | some leftBytes =>
      cases right : request.right with
      | none => simp [evaluate, left, right] at actual
      | some rightBytes =>
          cases scope : request.scope with
          | none => simp [evaluate, left, right, scope] at actual
          | some approved =>
              cases leftValid : validBytes leftBytes <;> cases rightValid : validBytes rightBytes <;>
                cases scopeValid : validScope approved <;>
                cases leftFits : approved.fits leftBytes <;> cases rightFits : approved.fits rightBytes <;>
                simp [evaluate, left, right, scope, leftValid, rightValid, scopeValid, leftFits, rightFits] at actual
              cases operation : program.operation with
              | constant result => simp [operation] at actual
              | compare selected =>
                  cases selected with
                  | none => simp [operation] at actual
                  | some operator =>
                      cases valid : validOperator operator <;> simp [operation, valid] at actual
                      cases actual
                      exact ⟨rfl, rfl, rfl, rfl⟩

theorem event_mismatch_is_sound (program request event)
    (actual : evaluate program request = .compared event) (unequal : mismatch event.checks) :
    event.left ≠ event.right := by
  apply actual_mismatch_proves_distinct (operator := event.operator)
  simpa [(event_shape actual).2.1] using unequal

theorem full_scan_result (left right : Bytes) :
    (scan left right .full).all Inspection.equal = decide (left = right) := by
  induction left generalizing right with
  | nil => cases right <;> simp [scan, Inspection.equal]
  | cons byte rest induction =>
      cases right with
      | nil => simp [scan, Inspection.equal]
      | cons other remaining =>
          by_cases equal : byte = other
          · subst other
            simpa [scan, Operator.next, Inspection.equal, Inspection.shift, List.all_map, Function.comp_def] using induction remaining
          · simp [scan, Inspection.equal, equal]

theorem full_comparison_excludes_187 (request reporting event)
    (actual : evaluate ⟨.compare (some .full), reporting⟩ request = .compared event) :
    ¬ PartialStringComparisonWeakness (model ⟨.compare (some .full), reporting⟩ request event actual) () := by
  have shape := event_shape actual
  have operator : event.operator = .full := by simpa using shape.1.symm
  have checked : event.checks = scan event.left event.right .full := by simpa [operator] using shape.2.1
  apply complete_or_decisive_excludes_partialStringComparison
  rcases full_scan_covers_or_mismatches event.left event.right with unequal | complete
  · left
    simpa [model, checked] using unequal
  · right
    intro factor required
    cases factor with
    | left position =>
        have bound : position ≤ event.left.length := by
          cases scope : event.scope with
          | whole => simpa [model, scope] using required
          | «prefix» length => exact Nat.le_of_lt (by simpa [model, scope] using required)
        simpa [model, examined, checked] using complete position (Or.inl bound)
    | right position =>
        have bound : position ≤ event.right.length := by
          cases scope : event.scope with
          | whole => simpa [model, scope] using required
          | «prefix» length => exact Nat.le_of_lt (by simpa [model, scope] using required)
        simpa [model, examined, checked] using complete position (Or.inr bound)

theorem decisive_mismatch_excludes_187 (program request event)
    (actual : evaluate program request = .compared event) (unequal : mismatch event.checks) :
    ¬ PartialStringComparisonWeakness (model program request event actual) () :=
  complete_or_decisive_excludes_partialStringComparison (Or.inl unequal)

theorem valid_comparison_available (left right scope operator reporting occurrence)
    (leftValid : validBytes left = true) (rightValid : validBytes right = true)
    (scopeValid : validScope scope = true) (operatorValid : validOperator operator = true)
    (leftFits : scope.fits left = true) (rightFits : scope.fits right = true) :
    let l := entity scope left
    let r := entity scope right
    let checks := scan l r operator
    evaluate ⟨.compare (some operator), reporting⟩ ⟨occurrence, some left, some right, some scope⟩ =
      .compared ⟨scope, l, r, operator, checks, checks.all Inspection.equal, report reporting l r checks⟩ := by
  simp [evaluate, leftValid, rightValid, scopeValid, operatorValid, leftFits, rightFits]

theorem every_result_is_audited (operation request history) :
    execute operation request history =
      (operation request, history ++ [⟨request.occurrence, summarize (operation request)⟩]) := rfl

theorem unknown_operands_are_not_strings (program occurrence) :
    evaluate program ⟨occurrence, none, some [], some .whole⟩ = .error .unknownLeft ∧
      evaluate program ⟨occurrence, some [], none, some .whole⟩ = .error .unknownRight ∧
      evaluate program ⟨occurrence, some [], some [], none⟩ = .error .unknownScope := ⟨rfl, rfl, rfl⟩

end CWE.PartialStringRuntime
