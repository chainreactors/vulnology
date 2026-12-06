import Vulnology.CWE.FileStoreOperations
import Vulnology.Theories.CheckedInputProperties
import Vulnology.Theories.CheckedInputExtensionProperties

/-! Structural facts about append-only creation in the authoritative store.
Historical resources retain their own snapshots; these laws preserve actual
node lookup and walks rather than equating different versioned resources. -/
namespace CWE.FileInformationRuntime

/-- Both ID and sibling-name freshness are explicit. Unrelated malformed rows
are not silently repaired or discarded by a successful append. -/
structure FreshNodeAppend (before after : Store) where
  node : Node
  appended : after = before ++ [node]
  freshId : ∀ old ∈ before, old.id ≠ node.id
  freshName : ∀ old ∈ before, old.parent = node.parent → old.name ≠ node.name

theorem nodeById_irrelevant_append (store : Store) (created : Node) (id : Nat)
    (different : id ≠ created.id) :
    nodeById (store ++ [created]) id = nodeById store id := by
  unfold nodeById
  simp only [List.map_append, List.map_singleton]
  apply CheckedInput.lookupUnique_append_singleton_irrelevant
  exact beq_eq_false_iff_ne.mpr different.symm

theorem nodeById_success_identifies_original_row (store : Store) (id : Nat) (node : Node)
    (actual : nodeById store id = .ok node) : node ∈ store ∧ node.id = id := by
  obtain ⟨entry, present, matched, same⟩ := CheckedInput.lookupUnique_success_mem actual
  obtain ⟨original, member, mapped⟩ := List.mem_map.mp present
  cases mapped
  subst node
  exact ⟨member, beq_iff_eq.mp matched⟩

theorem fresh_append_preserves_successful_node_lookup (before after : Store)
    (extension : FreshNodeAppend before after) (id : Nat) (node : Node)
    (actual : nodeById before id = .ok node) : nodeById after id = .ok node := by
  obtain ⟨stored, sameId⟩ := nodeById_success_identifies_original_row before id node actual
  rw [extension.appended, nodeById_irrelevant_append]
  · exact actual
  · rw [← sameId]
    exact extension.freshId node stored

/-- A successful old child lookup supplies its original ID, parent and name;
therefore a fresh sibling cannot introduce a second match for that lookup. -/
theorem fresh_append_preserves_successful_child_lookup (before after : Store)
    (extension : FreshNodeAppend before after) (parent name : Nat) (child : Node)
    (actual : unique .unknownPath .ambiguousPath name
      ((before.filter fun entry => entry.parent == some parent).map fun entry => (entry.name, entry)) =
        .ok child) :
    unique .unknownPath .ambiguousPath name
      ((after.filter fun entry => entry.parent == some parent).map fun entry => (entry.name, entry)) =
        .ok child := by
  obtain ⟨entry, present, matched, same⟩ := CheckedInput.lookupUnique_success_mem actual
  obtain ⟨old, filtered, mapped⟩ := List.mem_map.mp present
  cases mapped
  have stored := (List.mem_filter.mp filtered).1
  have oldParent : old.parent = some parent := beq_iff_eq.mp (List.mem_filter.mp filtered).2
  have oldName : old.name = name := beq_iff_eq.mp matched
  rw [extension.appended, List.filter_append, List.map_append]
  by_cases parentMatches : extension.node.parent = some parent
  · have different : extension.node.name ≠ name := by
      intro sameName
      exact extension.freshName old stored (oldParent.trans parentMatches.symm)
        (oldName.trans sameName.symm)
    simpa [List.filter_cons, parentMatches] using
      (CheckedInput.lookupUnique_append_singleton_irrelevant
        Failure.unknownPath Failure.ambiguousPath name extension.node.name extension.node
        ((before.filter fun entry => entry.parent == some parent).map fun entry => (entry.name, entry))
        (beq_eq_false_iff_ne.mpr different)).trans actual
  · simpa [List.filter_cons, parentMatches] using actual

theorem fresh_append_preserves_successful_walk (before after : Store)
    (extension : FreshNodeAppend before after) (start target : Node) (path : Path)
    (actual : walk before start path = .ok target) : walk after start path = .ok target := by
  induction path generalizing start with
  | nil => exact actual
  | cons name rest ih =>
      cases isDirectory : start.body != .directory with
      | true => simp [walk, isDirectory, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at actual
      | false =>
          cases childFound : unique .unknownPath .ambiguousPath name
              ((before.filter fun entry => entry.parent == some start.id).map fun entry => (entry.name, entry)) with
          | error reason => simp [walk, isDirectory, childFound, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at actual
          | ok child =>
              cases idFound : nodeById before child.id with
              | error reason => simp [walk, isDirectory, childFound, idFound, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at actual
              | ok checked =>
                  cases consistent : checked != child with
                  | true => simp [walk, isDirectory, childFound, idFound, consistent, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at actual
                  | false =>
                      have childAfter := fresh_append_preserves_successful_child_lookup
                        before after extension start.id name child childFound
                      have idAfter := fresh_append_preserves_successful_node_lookup
                        before after extension child.id checked idFound
                      have remaining : walk before child rest = .ok target := by
                        simpa [walk, isDirectory, childFound, idFound, consistent, bind, Except.bind, pure, Except.pure] using actual
                      simpa [walk, isDirectory, childAfter, idAfter, consistent, bind, Except.bind, pure, Except.pure] using ih child remaining

end CWE.FileInformationRuntime

namespace CWE.FileStoreOperations

open FileInformationRuntime

/-- A successful original creation supplies the actual parent, checked lower
writability, fresh append and exact post-resolution. No fabricated parent or
global store well-formedness premise is supplied by the caller. -/
theorem successful_creation_has_checked_fresh_append
    (routes : List (Path × Route)) (writable : List (Path × Bool))
    (before after : Store) (directory : Path) (name id : Nat) (body : Body)
    (actual : createFile routes writable before directory name id body = .ok after) :
    ∃ parent : Resolved,
      resolveWithRoutes routes before directory = .ok parent ∧
      parent.node.body = .directory ∧ body ≠ .directory ∧
      permissionToWriteWith writable parent.canonical = .ok () ∧
      ∃ extension : FreshNodeAppend before after,
        extension.node = ⟨id, some parent.node.id, name, body⟩ ∧
        resolveWithRoutes routes after (parent.canonical ++ [name]) =
          .ok ⟨parent.canonical ++ [name], extension.node⟩ := by
  cases parentFound : resolveWithRoutes routes before directory with
  | error reason => simp [createFile, parentFound, Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at actual
  | ok parent =>
      simp only [createFile, parentFound, Except.mapError, bind, Except.bind,
        pure, Except.pure] at actual
      split at actual
      · cases actual
      · rename_i parentDirectory
        split at actual
        · cases actual
        · rename_i leaf
          cases writableFound : permissionToWriteWith writable parent.canonical with
          | error reason => simp [writableFound, bind, Except.bind] at actual
          | ok granted =>
              cases granted
              simp only [writableFound, bind, Except.bind, pure, Except.pure] at actual
              split at actual
              · cases actual
              · rename_i freshId
                split at actual
                · cases actual
                · rename_i freshName
                  cases childFound : resolveWithRoutes routes
                      (before ++ [⟨id, some parent.node.id, name, body⟩])
                      (parent.canonical ++ [name]) with
                  | error reason => simp [childFound, Except.mapError, bind, Except.bind] at actual
                  | ok child =>
                      simp only [childFound, Except.mapError, bind, Except.bind,
                        pure, Except.pure] at actual
                      split at actual
                      · cases actual
                      · rename_i exactChild
                        cases actual
                        have newId : ∀ old ∈ before, old.id ≠ id := by
                          intro old present same
                          exact freshId (List.any_eq_true.mpr ⟨old, present, by simp [same]⟩)
                        have newName : ∀ old ∈ before,
                            old.parent = some parent.node.id → old.name ≠ name := by
                          intro old present sameParent sameName
                          apply freshName
                          apply List.contains_iff_mem.mpr
                          exact List.mem_map.mpr ⟨old,
                            List.mem_filter.mpr ⟨present, by simp [sameParent]⟩, sameName⟩
                        let extension : FreshNodeAppend before
                            (before ++ [⟨id, some parent.node.id, name, body⟩]) :=
                          ⟨⟨id, some parent.node.id, name, body⟩, rfl, newId, newName⟩
                        refine ⟨parent, rfl, Decidable.not_not.mp parentDirectory, leaf,
                          writableFound, extension, rfl, ?_⟩
                        have samePath : child.canonical = parent.canonical ++ [name] :=
                          Decidable.not_not.mp (fun different => exactChild (Or.inl different))
                        have sameNode : child.node = ⟨id, some parent.node.id, name, body⟩ :=
                          Decidable.not_not.mp (fun different => exactChild (Or.inr different))
                        have sameChild : child = ⟨parent.canonical ++ [name], extension.node⟩ := by
                          cases child
                          simp only at samePath sameNode
                          subst_vars
                          rfl
                        exact childFound.trans (congrArg Except.ok sameChild)

end CWE.FileStoreOperations
