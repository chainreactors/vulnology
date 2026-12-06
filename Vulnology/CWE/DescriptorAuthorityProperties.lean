import Vulnology.CWE.DescriptorInterpretation
import Vulnology.Theories.CheckedInputProperties

/-! Authority collection preserves the exact ordered legacy interpretation.
The laws below quantify over arbitrary receipt lists, including malformed
metadata. Only successful collection supplies completeness or domain evidence. -/
namespace CWE.DescriptorRuntime

private theorem forInAuthority_eq_fold {Item : Type} (items : List Item)
    (step : Item → AuthorityTable → Except Failure AuthorityTable) (seed : AuthorityTable) :
    forIn items seed (fun item table => ForInStep.yield <$> step item table) =
      items.foldlM (fun table item => step item table) seed := by
  simp

/-- The original implementation is retained only as a theorem expression.
This equality includes arbitrary seeds and the first exact error. -/
theorem checkedAuthorityFrom_eq_original (exposures : List Exposure)
    (operations : List IoOperation) (seed : AuthorityTable) :
    checkedAuthorityFrom exposures operations seed = (do
      let mut table := seed
      for exposure in exposures do
        for operation in operations do
          if exposure.slot.mode.allows operation then
            let intended ← CheckedInput.lookupUnique Failure.missingAuthority Failure.ambiguousAuthority operation exposure.authority
            let key : AuthorityKey := ⟨exposure.invocation.actual.occurrence,exposure.slot.owner,
              exposure.resource,operation⟩
            let prior := table.filter fun row => decide (row.1 = key)
            match prior with
            | [] => table := table ++ [(key,intended)]
            | [(_,decision)] => if decision ≠ intended then throw .contradictoryAuthority
            | _ => throw .ambiguousAuthority
      pure table) := by
  unfold checkedAuthorityFrom
  rw [← forInAuthority_eq_fold exposures (fun exposure table =>
    operations.foldlM (fun table operation => checkedAuthorityEntry table exposure operation) table) seed]
  simp only [pure_bind,bind_pure,bind_pure_comp]
  congr 1
  funext exposure table
  rw [← forInAuthority_eq_fold operations (fun operation table =>
    checkedAuthorityEntry table exposure operation) table]
  congr 1
  congr 1
  funext operation table
  by_cases allowed : exposure.slot.mode.allows operation = true
  · cases requested : CheckedInput.lookupUnique Failure.missingAuthority Failure.ambiguousAuthority operation exposure.authority with
    | error reason => simp [checkedAuthorityEntry,allowed,requested,Exposure.authorityKey,bind,pure,Functor.map,Except.bind,Except.pure,Except.map,throw,throwThe,MonadExceptOf.throw]
    | ok decision =>
        cases filtered : table.filter (fun row => decide (row.1 = exposure.authorityKey operation)) with
        | nil =>
            simp only [Exposure.authorityKey] at filtered
            simp [checkedAuthorityEntry,allowed,requested,Exposure.authorityKey,filtered,bind,pure,Functor.map,Except.bind,Except.pure,Except.map,throw,throwThe,MonadExceptOf.throw]
        | cons row rest =>
            simp only [Exposure.authorityKey] at filtered
            cases rest with
            | nil =>
                by_cases same : row.2 = decision <;>
                  simp [checkedAuthorityEntry,allowed,requested,Exposure.authorityKey,filtered,same,bind,pure,Functor.map,Except.bind,Except.pure,Except.map,throw,throwThe,MonadExceptOf.throw]
            | cons next rest => simp [checkedAuthorityEntry,allowed,requested,Exposure.authorityKey,filtered,bind,pure,Functor.map,Except.bind,Except.pure,Except.map,throw,throwThe,MonadExceptOf.throw]
  · simp [checkedAuthorityEntry,allowed,Except.pure,Except.map]

/-- A proof-only ordered flattening permits one list induction for both loops. -/
theorem checkedAuthorityFrom_eq_pairs (exposures : List Exposure)
    (operations : List IoOperation) (seed : AuthorityTable) :
    checkedAuthorityFrom exposures operations seed =
      (exposures.flatMap fun exposure => operations.map fun operation => (exposure,operation)).foldlM
        (fun table pair => checkedAuthorityEntry table pair.1 pair.2) seed := by
  induction exposures generalizing seed with
  | nil => rfl
  | cons exposure rest ih =>
      simp only [checkedAuthorityFrom,List.foldlM_cons,List.flatMap_cons,List.foldlM_append,
        List.foldlM_map]
      congr 1
      funext table
      exact ih table

private abbrev authorityRows (table : AuthorityTable) (key : AuthorityKey) : AuthorityTable :=
  table.filter fun row => decide (row.1 = key)

/-- An entry can only retain the table or append one complete known decision.
No validity premise is imposed on the incoming table. -/
theorem checkedAuthorityEntry_success {table after : AuthorityTable} {exposure : Exposure}
    {operation : IoOperation} (actual : checkedAuthorityEntry table exposure operation = .ok after) :
    (exposure.slot.mode.allows operation = false ∧ after = table) ∨
    ∃ decision, exposure.slot.mode.allows operation = true ∧
      CheckedInput.lookupUnique Failure.missingAuthority Failure.ambiguousAuthority operation exposure.authority = .ok decision ∧
      ((authorityRows table (exposure.authorityKey operation) = [] ∧
          after = table ++ [(exposure.authorityKey operation,decision)]) ∨
       (authorityRows table (exposure.authorityKey operation) = [(exposure.authorityKey operation,decision)] ∧
          after = table)) := by
  by_cases allowed : exposure.slot.mode.allows operation = true
  · right
    cases requested : CheckedInput.lookupUnique Failure.missingAuthority Failure.ambiguousAuthority operation exposure.authority with
    | error reason => simp [checkedAuthorityEntry,allowed,requested,bind,pure,Functor.map,Except.bind,Except.pure,Except.map,throw,throwThe,MonadExceptOf.throw] at actual
    | ok decision =>
        cases filtered : authorityRows table (exposure.authorityKey operation) with
        | nil =>
            have same : after = table ++ [(exposure.authorityKey operation,decision)] := by
              simpa [checkedAuthorityEntry,allowed,requested,authorityRows,filtered,bind,pure,Functor.map,Except.bind,Except.pure,Except.map,throw,throwThe,MonadExceptOf.throw] using actual.symm
            exact ⟨decision,allowed,rfl,Or.inl ⟨rfl,same⟩⟩
        | cons row rest =>
            cases rest with
            | nil =>
                have keyMatches : row.1 = exposure.authorityKey operation := by
                  have present : row ∈ authorityRows table (exposure.authorityKey operation) := by
                    rw [filtered]; simp
                  exact of_decide_eq_true (List.mem_filter.mp present).2
                by_cases sameDecision : row.2 = decision
                · have same : after = table := by
                    simpa [checkedAuthorityEntry,allowed,requested,authorityRows,filtered,sameDecision,bind,pure,Functor.map,Except.bind,Except.pure,Except.map,throw,throwThe,MonadExceptOf.throw] using actual.symm
                  have exactRow : row = (exposure.authorityKey operation,decision) := Prod.ext keyMatches sameDecision
                  exact ⟨decision,allowed,rfl,Or.inr ⟨congrArg (fun row => [row]) exactRow,same⟩⟩
                · simp [checkedAuthorityEntry,allowed,requested,authorityRows,filtered,sameDecision,bind,pure,Functor.map,Except.bind,Except.pure,Except.map,throw,throwThe,MonadExceptOf.throw] at actual
            | cons next rest => simp [checkedAuthorityEntry,allowed,requested,authorityRows,filtered,bind,pure,Functor.map,Except.bind,Except.pure,Except.map,throw,throwThe,MonadExceptOf.throw] at actual
  · left
    have denied : exposure.slot.mode.allows operation = false := by
      cases mode : exposure.slot.mode.allows operation <;> simp_all
    exact ⟨denied,by simpa [checkedAuthorityEntry,denied,pure,Except.pure] using actual.symm⟩

private theorem authorityRows_nil_iff (table : AuthorityTable) (key : AuthorityKey) :
    authorityRows table key = [] ↔ key ∉ table.map Prod.fst := by
  constructor
  · intro empty present
    obtain ⟨row,member,same⟩ := List.mem_map.mp present
    have matched : row ∈ authorityRows table key :=
      List.mem_filter.mpr ⟨member,by simp [same]⟩
    rw [empty] at matched
    cases matched
  · intro absent
    apply List.filter_eq_nil_iff.mpr
    intro row member matched
    have same : row.1 = key := of_decide_eq_true matched
    exact absent (List.mem_map.mpr ⟨row,member,same⟩)

private theorem authorityKeys_append {table : AuthorityTable} {key : AuthorityKey} {decision : Bool}
    (unique : (table.map Prod.fst).Nodup) (fresh : authorityRows table key = []) :
    ((table ++ [(key,decision)]).map Prod.fst).Nodup := by
  have absent : key ∉ table.map Prod.fst := (authorityRows_nil_iff table key).mp fresh
  rw [List.map_append]
  change (table.map Prod.fst ++ [key]).Nodup
  apply List.pairwise_append.mpr
  refine ⟨unique,by simp,?_⟩
  intro existing present next same
  have nextIsKey : next = key := by simpa using same
  subst next
  intro equal
  exact absent (equal ▸ present)

private theorem authorityRows_unique {table : AuthorityTable} {key : AuthorityKey} {decision : Bool}
    (unique : (table.map Prod.fst).Nodup) (present : (key,decision) ∈ table) :
    authorityRows table key = [(key,decision)] := by
  induction table with
  | nil => simp at present
  | cons row rest ih =>
      obtain ⟨actual,value⟩ := row
      have parts : actual ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
        simpa using unique
      by_cases same : actual = key
      · subst actual
        have empty : authorityRows rest key = [] := (authorityRows_nil_iff rest key).mpr parts.1
        rcases List.mem_cons.mp present with equal | later
        · have values : decision = value := congrArg Prod.snd equal
          subst decision
          simp only [authorityRows,List.filter_cons,Prod.fst,decide_true,if_true]
          exact congrArg (List.cons (key,value)) empty
        · exact False.elim (parts.1 (List.mem_map.mpr ⟨(key,decision),later,rfl⟩))
      · have later : (key,decision) ∈ rest := by
          rcases List.mem_cons.mp present with equal | later
          · exact False.elim (same (congrArg Prod.fst equal).symm)
          · exact later
        simpa only [authorityRows,List.filter_cons,Prod.fst,same,decide_false,if_false] using ih parts.2 later

private def RowOrigin (exposure : Exposure) (operation : IoOperation) (row : AuthorityKey × Bool) : Prop :=
  exposure.slot.mode.allows operation = true ∧ exposure.authorityKey operation = row.1 ∧
    CheckedInput.lookupUnique Failure.missingAuthority Failure.ambiguousAuthority operation exposure.authority = .ok row.2

private theorem authorityEntry_state {table after : AuthorityTable} {exposure : Exposure}
    {operation : IoOperation} (actual : checkedAuthorityEntry table exposure operation = .ok after) :
    table.IsPrefix after ∧
      ((table.map Prod.fst).Nodup → (after.map Prod.fst).Nodup) ∧
      (exposure.slot.mode.allows operation = true → ∃ decision,
        CheckedInput.lookupUnique Failure.missingAuthority Failure.ambiguousAuthority operation exposure.authority = .ok decision ∧
        (exposure.authorityKey operation,decision) ∈ after) ∧
      (∀ row ∈ after, row ∈ table ∨ RowOrigin exposure operation row) := by
  rcases checkedAuthorityEntry_success actual with ⟨denied,rfl⟩ | ⟨decision,allowed,requested,added | retained⟩
  · refine ⟨⟨[],by simp⟩,fun unique => unique,?_,?_⟩
    · intro allowed; rw [denied] at allowed; cases allowed
    · intro row present; exact Or.inl present
  · obtain ⟨fresh,rfl⟩ := added
    refine ⟨⟨[(exposure.authorityKey operation,decision)],rfl⟩,?_,?_,?_⟩
    · intro unique; exact authorityKeys_append unique fresh
    · intro _; exact ⟨decision,requested,List.mem_append_right _ (by simp)⟩
    · intro row present
      rcases List.mem_append.mp present with old | new
      · exact Or.inl old
      · have same : row = (exposure.authorityKey operation,decision) := by simpa using new
        subst row
        exact Or.inr ⟨allowed,rfl,requested⟩
  · obtain ⟨known,rfl⟩ := retained
    refine ⟨⟨[],by simp⟩,fun unique => unique,?_,?_⟩
    · intro _
      have present : (exposure.authorityKey operation,decision) ∈ authorityRows after (exposure.authorityKey operation) := by
        rw [known]; simp
      exact ⟨decision,requested,(List.mem_filter.mp present).1⟩
    · intro row present; exact Or.inl present

private theorem authorityFold_state (pairs : List (Exposure × IoOperation))
    {seed after : AuthorityTable} (unique : (seed.map Prod.fst).Nodup)
    (actual : pairs.foldlM (fun table pair => checkedAuthorityEntry table pair.1 pair.2) seed = .ok after) :
    (after.map Prod.fst).Nodup ∧ seed.IsPrefix after ∧
      (∀ pair ∈ pairs, pair.1.slot.mode.allows pair.2 = true → ∃ decision,
        CheckedInput.lookupUnique Failure.missingAuthority Failure.ambiguousAuthority pair.2 pair.1.authority = .ok decision ∧
        (pair.1.authorityKey pair.2,decision) ∈ after) ∧
      (∀ row ∈ after, row ∈ seed ∨ ∃ pair ∈ pairs, RowOrigin pair.1 pair.2 row) := by
  induction pairs generalizing seed with
  | nil =>
      have same : seed = after := by simpa [List.foldlM_nil,pure,Except.pure] using actual
      subst after
      exact ⟨unique,⟨[],by simp⟩,by simp,fun _ present => Or.inl present⟩
  | cons pair rest ih =>
      cases step : checkedAuthorityEntry seed pair.1 pair.2 with
      | error reason => simp [List.foldlM_cons,step,bind,Except.bind] at actual
      | ok next =>
          have tail : rest.foldlM (fun table pair => checkedAuthorityEntry table pair.1 pair.2) next = .ok after := by
            simpa [List.foldlM_cons,step,bind,Except.bind] using actual
          obtain ⟨seedPrefix,keepsUnique,newKnown,newOrigin⟩ := authorityEntry_state step
          obtain ⟨finalUnique,tailPrefix,tailKnown,tailOrigin⟩ := ih (keepsUnique unique) tail
          refine ⟨finalUnique,seedPrefix.trans tailPrefix,?_,?_⟩
          · intro candidate present allowed
            rcases List.mem_cons.mp present with equal | later
            · subst candidate
              obtain ⟨decision,requested,present⟩ := newKnown allowed
              exact ⟨decision,requested,tailPrefix.sublist.mem present⟩
            · exact tailKnown candidate later allowed
          · intro row present
            rcases tailOrigin row present with prior | later
            · rcases newOrigin row prior with original | current
              · exact Or.inl original
              · exact Or.inr ⟨pair,by simp,current⟩
            · obtain ⟨candidate,present,origin⟩ := later
              exact Or.inr ⟨candidate,List.mem_cons_of_mem _ present,origin⟩

/-- Successful projection contains exactly the known decisions of actual
allowed capabilities. Each key appears once, even when multiple slots agree. -/
theorem checkedAuthority_complete {machine : Machine} {table : AuthorityTable}
    (actual : checkedAuthority machine = .ok table) :
    (table.map Prod.fst).Nodup ∧
      (∀ exposure ∈ machine.exposures, ∀ operation, exposure.slot.mode.allows operation = true →
        ∃ decision, CheckedInput.lookupUnique Failure.missingAuthority Failure.ambiguousAuthority operation exposure.authority = .ok decision ∧
          table.filter (fun row => decide (row.1 = exposure.authorityKey operation)) = [(exposure.authorityKey operation,decision)]) ∧
      (∀ row ∈ table, ∃ exposure ∈ machine.exposures, ∃ operation,
        exposure.slot.mode.allows operation = true ∧ exposure.authorityKey operation = row.1 ∧
        CheckedInput.lookupUnique Failure.missingAuthority Failure.ambiguousAuthority operation exposure.authority = .ok row.2) := by
  let pairs := machine.exposures.flatMap fun exposure => [IoOperation.read,.write].map fun operation => (exposure,operation)
  have collected : pairs.foldlM (fun table pair => checkedAuthorityEntry table pair.1 pair.2) [] = .ok table := by
    simpa only [checkedAuthority,checkedAuthorityFrom_eq_pairs] using actual
  obtain ⟨unique,_,known,origins⟩ := authorityFold_state pairs (by simp) collected
  refine ⟨unique,?_,?_⟩
  · intro exposure present operation allowed
    have operationPresent : operation ∈ [IoOperation.read,.write] := by cases operation <;> simp
    have pairPresent : (exposure,operation) ∈ pairs :=
      List.mem_flatMap.mpr ⟨exposure,present,List.mem_map.mpr ⟨operation,operationPresent,rfl⟩⟩
    obtain ⟨decision,requested,member⟩ := known (exposure,operation) pairPresent allowed
    exact ⟨decision,requested,authorityRows_unique unique member⟩
  · intro row present
    rcases origins row present with impossible | source
    · cases impossible
    · obtain ⟨pair,member,origin⟩ := source
      obtain ⟨exposure,present,operation,_,same⟩ :=
        (show ∃ exposure ∈ machine.exposures, ∃ operation ∈ [IoOperation.read,.write], (exposure,operation) = pair from
          by simpa only [pairs,List.mem_flatMap,List.mem_map] using member)
      subst pair
      exact ⟨exposure,present,operation,origin⟩

private theorem authority_find_of_rows {table : AuthorityTable} {key : AuthorityKey} {decision : Bool}
    (rows : authorityRows table key = [(key,decision)]) :
    (table.find? (fun row => decide (row.1 = key))).map Prod.snd = some decision := by
  have exactRows : table.filter (fun row => decide (row.1 = key)) = [(key,decision)] := rows
  rw [← List.head?_filter,exactRows]
  rfl

/-- An actual capability's decision is backed by exactly one original receipt
row. BEq matching stays explicit; no equality coherence is silently assumed. -/
theorem actual_exposure_has_unique_authority {run : AdmittedRun} {exposure : Exposure}
    {operation : IoOperation} (present : exposure ∈ run.machine.exposures)
    (allowed : exposure.slot.mode.allows operation = true) :
    ∃ decision row,
      receiptAuthority run exposure.invocation.actual.occurrence exposure.slot.owner exposure.resource operation = some decision ∧
      exposure.authority.filter (fun entry => entry.1 == operation) = [row] ∧
      row.2 = decision ∧ row ∈ exposure.authority := by
  obtain ⟨decision,requested,rows⟩ := (checkedAuthority_complete run.checked).2.1 exposure present operation allowed
  obtain ⟨row,singleton,same,member⟩ := CheckedInput.lookupUnique_success_singleton requested
  exact ⟨decision,row,authority_find_of_rows rows,singleton,same,member⟩

/-- Every actual descriptor capability has a unique known policy decision.
This totality is scoped to canIO, not merely resource availability. -/
theorem canIO_has_unique_known_intendedIO {run : AdmittedRun}
    {occurrence child descriptor resource operation}
    (capability : (descriptorModel run).canIO occurrence child descriptor resource operation) :
    ∃ decision : Bool, (descriptorModel run).intendedIO occurrence child resource operation = some decision ∧
      ∀ other : Bool, (descriptorModel run).intendedIO occurrence child resource operation = some other → other = decision := by
  obtain ⟨exposure,⟨present,actual⟩,sameChild,_,sameResource,allowed⟩ := capability
  obtain ⟨decision,_,known,_,_,_⟩ := actual_exposure_has_unique_authority present allowed
  have bound : (descriptorModel run).intendedIO occurrence child resource operation = some decision := by
    simpa only [descriptorModel,actual,sameChild,sameResource] using known
  refine ⟨decision,bound,?_⟩
  intro other otherKnown
  exact Option.some.inj (otherKnown.symm.trans bound)

/-- Every projected row comes from an actual capability and its known receipt.
No extra authority may be supplied by a seeded table at model admission. -/
theorem admitted_authority_row_provenance {run : AdmittedRun} {row : AuthorityKey × Bool}
    (present : row ∈ run.authority) :
    ∃ exposure ∈ run.machine.exposures, ∃ operation,
      exposure.slot.mode.allows operation = true ∧ exposure.authorityKey operation = row.1 ∧
      CheckedInput.lookupUnique Failure.missingAuthority Failure.ambiguousAuthority operation exposure.authority = .ok row.2 :=
  (checkedAuthority_complete run.checked).2.2 row present

private theorem intendedIO_some_has_capability {run : AdmittedRun}
    {occurrence child resource operation decision}
    (known : (descriptorModel run).intendedIO occurrence child resource operation = some decision) :
    ∃ descriptor, (descriptorModel run).canIO occurrence child descriptor resource operation := by
  obtain ⟨row,found,_⟩ := Option.map_eq_some'.mp known
  have member : row ∈ run.authority := List.mem_of_find?_eq_some found
  have bound : row.1 = AuthorityKey.mk occurrence child resource operation :=
    of_decide_eq_true (List.find?_some (p := fun candidate : AuthorityKey × Bool =>
      decide (candidate.1 = AuthorityKey.mk occurrence child resource operation)) found)
  obtain ⟨exposure,present,actualOperation,allowed,keyMatches,_⟩ := admitted_authority_row_provenance member
  have sameKey : exposure.authorityKey actualOperation = AuthorityKey.mk occurrence child resource operation :=
    keyMatches.trans bound
  have actual : exposure.invocation.actual.occurrence = occurrence := congrArg AuthorityKey.occurrence sameKey
  have sameChild : exposure.slot.owner = child := congrArg AuthorityKey.child sameKey
  have sameResource : exposure.resource = resource := congrArg AuthorityKey.resource sameKey
  have sameOperation : actualOperation = operation := congrArg AuthorityKey.operation sameKey
  subst actualOperation
  exact ⟨exposure.opening.handle,exposure,⟨present,actual⟩,sameChild,rfl,sameResource,allowed⟩

/-- intendedIO has no descriptor parameter. Its absent domain excludes every
actual descriptor at the queried child/resource/operation key. -/
theorem intendedIO_none_iff_no_actual_capability (run : AdmittedRun)
    (occurrence : Nat) (child : Process) (resource : Resource) (operation : IoOperation) :
    (descriptorModel run).intendedIO occurrence child resource operation = none ↔
      ¬ ∃ descriptor, (descriptorModel run).canIO occurrence child descriptor resource operation := by
  constructor
  · intro absent ⟨descriptor,capability⟩
    obtain ⟨decision,known,_⟩ := canIO_has_unique_known_intendedIO capability
    rw [absent] at known
    cases known
  · intro unavailable
    cases actual : (descriptorModel run).intendedIO occurrence child resource operation with
    | none => rfl
    | some decision => exact False.elim (unavailable (intendedIO_some_has_capability actual))

end CWE.DescriptorRuntime
