import Vulnology.CWE.FileStoreCreationProperties

/-! Local path identities derived from the original successful walker. A
checked root and its original root guard remain explicit; no global tree or
well-formed-store assumption is imposed on unrelated nodes. -/
namespace CWE.FileInformationRuntime

/-- A stored row with this ID must be the row returned by the original unique
lookup. This uses lawful Nat keys, not an assumed LawfulBEq instance for Node. -/
theorem successful_node_lookup_determines_every_matching_stored_node
    (store : Store) (id : Nat) (actual stored : Node)
    (found : nodeById store id = .ok actual) (present : stored ∈ store)
    (sameId : stored.id = id) : stored = actual := by
  have exactRows := (CheckedInput.lookupUnique_success_exact found).1
  have member : (stored.id, stored) ∈
      (store.map fun node => (node.id, node)).filter (fun row => row.1 == id) := by
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨stored, present, rfl⟩, by simp [sameId]⟩
  rw [exactRows] at member
  exact congrArg Prod.snd (List.mem_singleton.mp member)

private theorem successful_walk_cons (store : Store) (start target : Node)
    (name : Nat) (rest : Path) (actual : walk store start (name :: rest) = .ok target) :
    ∃ child, child.parent = some start.id ∧ child.name = name ∧
      nodeById store child.id = .ok child ∧ walk store child rest = .ok target := by
  cases directory : start.body != .directory with
  | true =>
      simp [walk, directory, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at actual
  | false =>
      cases childFound : unique .unknownPath .ambiguousPath name
          ((store.filter fun entry => entry.parent == some start.id).map fun entry => (entry.name, entry)) with
      | error reason => simp [walk, directory, childFound, bind, Except.bind, pure, Except.pure] at actual
      | ok child =>
          obtain ⟨entry, present, matched, same⟩ := CheckedInput.lookupUnique_success_mem childFound
          obtain ⟨stored, filtered, mapped⟩ := List.mem_map.mp present
          cases mapped
          subst child
          have storedPresent := (List.mem_filter.mp filtered).1
          have parent : stored.parent = some start.id :=
            beq_iff_eq.mp (List.mem_filter.mp filtered).2
          have named : stored.name = name := beq_iff_eq.mp matched
          cases idFound : nodeById store stored.id with
          | error reason => simp [walk, directory, childFound, idFound, bind, Except.bind, pure, Except.pure] at actual
          | ok checked =>
              have sameNode := successful_node_lookup_determines_every_matching_stored_node
                store stored.id checked stored idFound storedPresent rfl
              subst checked
              cases consistent : stored != stored with
              | true =>
                  simp [walk, directory, childFound, idFound, consistent, bind, Except.bind, pure, Except.pure,
                    throw, throwThe, MonadExceptOf.throw] at actual
              | false =>
                  refine ⟨stored, parent, named, idFound, ?_⟩
                  simpa [walk, directory, childFound, idFound, consistent,
                    bind, Except.bind, pure, Except.pure] using actual

theorem successful_walk_retains_checked_target (store : Store) (start target : Node)
    (path : Path) (startChecked : nodeById store start.id = .ok start)
    (actual : walk store start path = .ok target) : nodeById store target.id = .ok target := by
  induction path generalizing start with
  | nil =>
      have same : start = target := Except.ok.inj actual
      subst target
      exact startChecked
  | cons name rest ih =>
      obtain ⟨child, _, _, checked, remaining⟩ := successful_walk_cons store start target name rest actual
      exact ih child checked remaining

/-- Composition is an equation of the existing walker, including its exact
first errors. It does not introduce a second path traversal. -/
theorem original_walk_append (store : Store) (start : Node) (first rest : Path) :
    walk store start (first ++ rest) = (do
      let middle ← walk store start first
      walk store middle rest) := by
  induction first generalizing start with
  | nil => rfl
  | cons name tail ih =>
      cases directory : start.body != .directory with
      | true =>
          simp [walk, directory, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      | false =>
          cases childFound : unique .unknownPath .ambiguousPath name
              ((store.filter fun entry => entry.parent == some start.id).map fun entry => (entry.name, entry)) with
          | error reason => simp [walk, directory, childFound, bind, Except.bind, pure, Except.pure]
          | ok child =>
              cases idFound : nodeById store child.id with
              | error reason => simp [walk, directory, childFound, idFound, bind, Except.bind, pure, Except.pure]
              | ok checked =>
                  cases consistent : checked != child with
                  | true =>
                      simp [walk, directory, childFound, idFound, consistent,
                        bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
                  | false =>
                      simpa [walk, directory, childFound, idFound, consistent,
                        bind, Except.bind, pure, Except.pure] using ih child

theorem successful_walk_last_step (store : Store) (start target : Node)
    (initialPath : Path) (name : Nat) (startChecked : nodeById store start.id = .ok start)
    (actual : walk store start (initialPath ++ [name]) = .ok target) :
    ∃ parent, walk store start initialPath = .ok parent ∧
      nodeById store parent.id = .ok parent ∧
      target.parent = some parent.id ∧ target.name = name := by
  rw [original_walk_append] at actual
  cases reached : walk store start initialPath with
  | error reason => simp [reached, bind, Except.bind, pure, Except.pure] at actual
  | ok parent =>
      have last : walk store parent [name] = .ok target := by
        simpa [reached, bind, Except.bind, pure, Except.pure] using actual
      obtain ⟨child, parentId, childName, _, returned⟩ := successful_walk_cons store parent target name [] last
      have same : child = target := Except.ok.inj returned
      subst child
      exact ⟨parent, rfl,
        successful_walk_retains_checked_target store start parent initialPath startChecked reached,
        parentId, childName⟩

private theorem path_empty_or_last (path : Path) :
    path = [] ∨ ∃ initialPath name, path = initialPath ++ [name] := by
  cases reversed : path.reverse with
  | nil =>
      left
      have same := congrArg List.reverse reversed
      simpa using same
  | cons name reversedInitial =>
      exact Or.inr ⟨reversedInitial.reverse, name, List.reverse_eq_cons_iff.mp reversed⟩

/-- Both original root checks remain visible. Successful child lookup itself
supplies the local unique-ID obligations needed along the two actual paths. -/
theorem successful_paths_from_checked_root_are_unique
    (store : Store) (root target : Node) (left right : Path)
    (rootFound : nodeById store 0 = .ok root)
    (rootAccepted : (root.parent != none || root.body != .directory) = false)
    (leftActual : walk store root left = .ok target)
    (rightActual : walk store root right = .ok target) : left = right := by
  have rootParent : root.parent = none :=
    bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp rootAccepted).1
  have checkedRoot : nodeById store root.id = .ok root := by
    rw [(nodeById_success_identifies_original_row store 0 root rootFound).2]
    exact rootFound
  have reverseInduction : ∀ reversedLeft : Path, ∀ target right,
      walk store root reversedLeft.reverse = .ok target →
      walk store root right = .ok target → reversedLeft.reverse = right := by
    intro reversedLeft
    induction reversedLeft with
    | nil =>
        intro target right leftRun rightRun
        have same : root = target := Except.ok.inj leftRun
        subst target
        rcases path_empty_or_last right with empty | ⟨initialPath, name, samePath⟩
        · exact empty.symm
        · rw [samePath] at rightRun
          obtain ⟨parent, _, _, parentId, _⟩ :=
            successful_walk_last_step store root root initialPath name checkedRoot rightRun
          cases rootParent.symm.trans parentId
    | cons name reversedInitial ih =>
        intro target right leftRun rightRun
        have leftLast : walk store root (reversedInitial.reverse ++ [name]) = .ok target := by
          simpa using leftRun
        obtain ⟨leftParent, leftPrefix, leftChecked, leftParentId, leftName⟩ :=
          successful_walk_last_step store root target reversedInitial.reverse name checkedRoot leftLast
        rcases path_empty_or_last right with empty | ⟨rightInitial, rightName, samePath⟩
        · rw [empty] at rightRun
          have same : root = target := Except.ok.inj rightRun
          subst target
          cases rootParent.symm.trans leftParentId
        · rw [samePath] at rightRun ⊢
          obtain ⟨rightParent, rightPrefix, rightChecked, rightParentId, rightLastName⟩ :=
            successful_walk_last_step store root target rightInitial rightName checkedRoot rightRun
          have sameId : leftParent.id = rightParent.id :=
            Option.some.inj (leftParentId.symm.trans rightParentId)
          rw [sameId] at leftChecked
          have sameParent : leftParent = rightParent :=
            Except.ok.inj (leftChecked.symm.trans rightChecked)
          have samePrefix : reversedInitial.reverse = rightInitial :=
            ih leftParent rightInitial leftPrefix (by simpa [sameParent] using rightPrefix)
          have sameName : name = rightName := leftName.symm.trans rightLastName
          simp [samePrefix, sameName]
  simpa using reverseInduction left.reverse target right (by simpa using leftActual) rightActual

private theorem resolved_suffix_retains_checked_root (store : Store)
    (canonical : Path) (resolved : Resolved)
    (actual : (do
      let root ← nodeById store 0
      if root.parent != none || root.body != .directory then throw Failure.ambiguousPath
      let node ← walk store root canonical
      pure (⟨canonical, node⟩ : Resolved)) = .ok resolved) :
    ∃ root, nodeById store 0 = .ok root ∧
      (root.parent != none || root.body != .directory) = false ∧
      walk store root resolved.canonical = .ok resolved.node := by
  cases rootFound : nodeById store 0 with
  | error reason => simp [rootFound, bind, Except.bind, pure, Except.pure] at actual
  | ok root =>
      cases rootAccepted : root.parent != none || root.body != .directory with
      | true =>
          simp [rootFound, rootAccepted, bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at actual
      | false =>
          cases reached : walk store root canonical with
          | error reason => simp [rootFound, rootAccepted, reached, bind, Except.bind, pure, Except.pure] at actual
          | ok node =>
              simp only [rootFound, rootAccepted, Bool.false_eq_true, if_false,
                reached, bind, Except.bind, pure, Except.pure] at actual
              cases actual
              exact ⟨root, rfl, rootAccepted, reached⟩

theorem successful_resolution_retains_checked_root_and_walk
    (routes : List (Path × Route)) (store : Store) (path : Path) (resolved : Resolved)
    (actual : resolveWithRoutes routes store path = .ok resolved) :
    ∃ root, nodeById store 0 = .ok root ∧
      (root.parent != none || root.body != .directory) = false ∧
      walk store root resolved.canonical = .ok resolved.node := by
  unfold resolveWithRoutes at actual
  cases routeFound : unique .unknownAlias .ambiguousAlias path routes with
  | error reason => simp [routeFound, bind, Except.bind, pure, Except.pure] at actual
  | ok route =>
      cases route with
      | direct =>
          apply resolved_suffix_retains_checked_root store path resolved
          simpa only [routeFound, bind, Except.bind, pure, Except.pure] using actual
      | alias canonical =>
          cases targetFound : unique .unknownAlias .ambiguousAlias canonical routes with
          | error reason => simp [routeFound, targetFound, bind, Except.bind, pure, Except.pure] at actual
          | ok targetRoute =>
              cases targetRoute with
              | alias unsupported =>
                  simp [routeFound, targetFound, bind, Except.bind, pure, Except.pure,
                    throw, throwThe, MonadExceptOf.throw] at actual
              | direct =>
                  apply resolved_suffix_retains_checked_root store canonical resolved
                  simpa only [routeFound, targetFound, bind, Except.bind, pure, Except.pure] using actual

theorem successful_resolutions_of_same_node_have_one_canonical_path
    (routes : List (Path × Route)) (store : Store) (left right : Path)
    (first second : Resolved)
    (firstActual : resolveWithRoutes routes store left = .ok first)
    (secondActual : resolveWithRoutes routes store right = .ok second)
    (sameNode : first.node = second.node) : first.canonical = second.canonical := by
  obtain ⟨root, rootFound, rootAccepted, firstWalk⟩ :=
    successful_resolution_retains_checked_root_and_walk routes store left first firstActual
  obtain ⟨otherRoot, otherFound, _, secondWalk⟩ :=
    successful_resolution_retains_checked_root_and_walk routes store right second secondActual
  have sameRoot : root = otherRoot := Except.ok.inj (rootFound.symm.trans otherFound)
  subst otherRoot
  apply successful_paths_from_checked_root_are_unique store root first.node
    first.canonical second.canonical rootFound rootAccepted firstWalk
  simpa [sameNode] using secondWalk

end CWE.FileInformationRuntime
