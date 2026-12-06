import Vulnology.CWE.FileStorePathProperties

/-! A fresh append preserves each original successful canonical resolution,
including the full returned node. Used prefixes are obtained from the original
walk equation; unrelated malformed rows need no global well-formedness rule. -/
namespace CWE.FileInformationRuntime

theorem successful_resolution_retains_checked_target
    (routes : List (Path × Route)) (store : Store) (path : Path) (resolved : Resolved)
    (actual : resolveWithRoutes routes store path = .ok resolved) :
    nodeById store resolved.node.id = .ok resolved.node := by
  obtain ⟨root, rootFound, _, reached⟩ :=
    successful_resolution_retains_checked_root_and_walk routes store path resolved actual
  have checkedRoot : nodeById store root.id = .ok root := by
    rw [(nodeById_success_identifies_original_row store 0 root rootFound).2]
    exact rootFound
  exact successful_walk_retains_checked_target store root resolved.node resolved.canonical checkedRoot reached

theorem successful_walk_supplies_original_prefix (store : Store) (start target : Node)
    (path : Path) (length : Nat) (actual : walk store start path = .ok target) :
    ∃ node, walk store start (path.take length) = .ok node ∧
      walk store node (path.drop length) = .ok target := by
  have split : walk store start (path.take length ++ path.drop length) = .ok target := by
    simpa only [List.take_append_drop] using actual
  rw [original_walk_append] at split
  cases reached : walk store start (path.take length) with
  | error reason => simp [reached, bind, Except.bind, pure, Except.pure] at split
  | ok node =>
      exact ⟨node, rfl, by simpa [reached, bind, Except.bind, pure, Except.pure] using split⟩

theorem fresh_append_preserves_every_used_prefix (before after : Store)
    (extension : FreshNodeAppend before after) (start target : Node) (path : Path)
    (checkedStart : nodeById before start.id = .ok start)
    (actual : walk before start path = .ok target) :
    ∀ length, ∃ node,
      walk before start (path.take length) = .ok node ∧
      walk after start (path.take length) = .ok node ∧
      nodeById before node.id = .ok node ∧ nodeById after node.id = .ok node := by
  intro length
  obtain ⟨node, reached, _⟩ := successful_walk_supplies_original_prefix before start target path length actual
  have checked := successful_walk_retains_checked_target before start node (path.take length) checkedStart reached
  exact ⟨node, reached, fresh_append_preserves_successful_walk before after extension start node _ reached,
    checked, fresh_append_preserves_successful_node_lookup before after extension node.id node checked⟩

private theorem preserve_checked_resolution_suffix (before after : Store)
    (extension : FreshNodeAppend before after) (canonical : Path) (resolved : Resolved)
    (actual : (do
      let root ← nodeById before 0
      if root.parent != none || root.body != .directory then throw Failure.ambiguousPath
      let node ← walk before root canonical
      pure (⟨canonical, node⟩ : Resolved)) = .ok resolved) :
    (do
      let root ← nodeById after 0
      if root.parent != none || root.body != .directory then throw Failure.ambiguousPath
      let node ← walk after root canonical
      pure (⟨canonical, node⟩ : Resolved)) = .ok resolved := by
  cases rootFound : nodeById before 0 with
  | error reason => simp [rootFound, bind, Except.bind, pure, Except.pure] at actual
  | ok root =>
      cases accepted : root.parent != none || root.body != .directory with
      | true =>
          simp [rootFound, accepted, bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at actual
      | false =>
          cases reached : walk before root canonical with
          | error reason => simp [rootFound, accepted, reached, bind, Except.bind, pure, Except.pure] at actual
          | ok node =>
              have currentRoot := fresh_append_preserves_successful_node_lookup before after extension 0 root rootFound
              have currentWalk := fresh_append_preserves_successful_walk before after extension root node canonical reached
              simpa [rootFound, currentRoot, accepted, reached, currentWalk,
                bind, Except.bind, pure, Except.pure] using actual

/-- Only the original successful result is preserved. An old unknown path may
become the newly created path, so no equality of every resolver outcome is
claimed. Direct routes and checked single-hop aliases retain their full result. -/
theorem fresh_append_preserves_complete_successful_resolution
    (routes : List (Path × Route)) (before after : Store) (extension : FreshNodeAppend before after)
    (path : Path) (resolved : Resolved)
    (actual : resolveWithRoutes routes before path = .ok resolved) :
    resolveWithRoutes routes after path = .ok resolved := by
  unfold resolveWithRoutes at actual ⊢
  cases routeFound : unique .unknownAlias .ambiguousAlias path routes with
  | error reason => simp [routeFound, bind, Except.bind, pure, Except.pure] at actual
  | ok route =>
      cases route with
      | direct =>
          simp only [routeFound, bind, Except.bind, pure, Except.pure] at actual ⊢
          exact preserve_checked_resolution_suffix before after extension path resolved actual
      | alias canonical =>
          cases targetFound : unique .unknownAlias .ambiguousAlias canonical routes with
          | error reason => simp [routeFound, targetFound, bind, Except.bind, pure, Except.pure] at actual
          | ok targetRoute =>
              cases targetRoute with
              | alias unsupported =>
                  simp [routeFound, targetFound, bind, Except.bind, pure, Except.pure,
                    throw, throwThe, MonadExceptOf.throw] at actual
              | direct =>
                  simp only [routeFound, targetFound, bind, Except.bind, pure, Except.pure] at actual ⊢
                  exact preserve_checked_resolution_suffix before after extension canonical resolved actual

end CWE.FileInformationRuntime
