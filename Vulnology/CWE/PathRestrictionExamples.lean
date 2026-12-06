import Vulnology.Mod.ReferenceResolution
import Vulnology.CWE.CWE36AbsolutePathTraversal

/-! A small, explicit slash-path resolver. Locations list innermost components
first. This is not a POSIX/Windows filesystem model: symlinks, mounts, encodings,
case folding and concurrent namespace changes require their own interpretation. -/
namespace CWE.PathExamples

abbrev Location := List String

abbrev beneath (root target : Location) : Prop := root.isSuffixOf target = true

theorem beneath_iff_component_suffix (root target : Location) :
    beneath root target ↔ root.IsSuffix target := List.isSuffixOf_iff_suffix

def advance (current : Location) (component : String) : Location :=
  if component = ".." then current.tail
  else if component = "" ∨ component = "." then current
  else component :: current

def slashComponents : List Char → List (List Char)
  | [] => [[]]
  | '/' :: rest => [] :: slashComponents rest
  | character :: rest => match slashComponents rest with
    | [] => [[character]]
    | component :: more => (character :: component) :: more

def components (path : String) : List String :=
  (slashComponents path.toList).map String.mk

def rooted (path : String) : Bool := path.toList.head? == some '/'

def resolveRelative (root : Location) (path : String) : Location :=
  (components path).foldl advance root

def resolve (root : Location) (path : String) : Location :=
  resolveRelative (if rooted path then [] else root) path

def ignoringParents (root : Location) (path : String) : Location :=
  (components path).foldl
    (fun current component => if component = ".." then current else advance current component)
    (if rooted path then [] else root)

def confine (root target : Location) : Option Location :=
  if root.isSuffixOf target then some target else none

theorem confine_returns_beneath {root target returned : Location}
    (delivered : confine root target = some returned) : beneath root returned := by
  unfold confine at delivered
  split at delivered
  next valid =>
    have equal := Option.some.inj delivered
    exact equal ▸ valid
  next => cases delivered

abbrev root : Location := ["sandbox"]

abbrev paths : PathRestriction String Location Location where
  reference := {
    inScope := fun _ => True
    supplied := fun input path => path = input
    resolves := fun _ path target => target = resolve root path
    intended := fun _ target => beneath root target
    uses := fun input path target => path = input ∧ target = resolve root path }
  root := fun _ => root
  beneath := beneath
  directoryPolicy := by intro _ _; rfl
  externallyConstructed := fun input path => path = input
  specialResolution := fun _ path target => target ≠ path :: root
  parentTraversal := fun _ path target => ".." ∈ components path ∧
    beneath root (ignoringParents root path) ∧ target = resolve root path
  baseRedirection := fun _ path target => rooted path = true ∧
    beneath root (resolveRelative root path) ∧ target = resolve root path

theorem parent_escape : RelativePathTraversal paths "../secret" := by
  refine ⟨trivial, "../secret", ["secret"], ⟨rfl, rfl, ?_, rfl, ?_⟩, ?_⟩
  · decide
  · decide
  · exact ⟨by decide, by decide, rfl⟩

theorem absolute_escape : AbsolutePathTraversal paths "/secret" := by
  refine ⟨trivial, "/secret", ["secret"], ⟨rfl, rfl, ?_, rfl, ?_⟩, ?_⟩
  · decide
  · decide
  · exact ⟨rfl, by decide, rfl⟩

theorem parent_lifts_to_path : PathTraversal paths "../secret" :=
  relativePathTraversal_implies_pathTraversal parent_escape

theorem absolute_lifts_to_path : PathTraversal paths "/secret" :=
  absolutePathTraversal_implies_pathTraversal absolute_escape

theorem used_parent_lifts_to_reference : IncorrectlyResolvedReference paths.reference "../secret" := by
  apply usedPathTraversal_implies_incorrectResolution parent_lifts_to_path
  intro path target escape
  exact ⟨escape.1, escape.2.2.2.1⟩

theorem harmless_parent_is_confined : ¬ PathTraversal paths "sub/../file" := by
  rintro ⟨_, path, target, rfl, _, _, resolved, outside⟩
  have equal : target = ["file", "sandbox"] := resolved
  rw [equal] at outside
  exact outside (by decide)

theorem dots_inside_name_are_not_navigation : ¬ PathTraversal paths "file..name" := by
  rintro ⟨_, path, target, rfl, _, _, resolved, outside⟩
  have equal : target = ["file..name", "sandbox"] := resolved
  rw [equal] at outside
  exact outside (by decide)

abbrev unconsumed : PathRestriction String Location Location :=
  { paths with reference := { paths.reference with uses := fun _ _ _ => False } }

theorem escape_does_not_imply_resource_use :
    PathTraversal unconsumed "../secret" ∧
      ¬ IncorrectlyResolvedReference unconsumed.reference "../secret" := by
  refine ⟨parent_lifts_to_path, ?_⟩
  rintro ⟨_, _, _, _, _, used, _⟩
  exact used

abbrev internalName : PathRestriction String Location Location :=
  { paths with externallyConstructed := fun _ _ => False }

theorem internal_reference_can_escape_without_external_path_traversal :
    IncorrectlyResolvedReference internalName.reference "../secret" ∧
      ¬ PathTraversal internalName "../secret" := by
  refine ⟨used_parent_lifts_to_reference, ?_⟩
  rintro ⟨_, _, _, _, external, _⟩
  exact external

abbrev guarded (base : Location) : PathRestriction String Location Location where
  reference := {
    inScope := fun _ => True
    supplied := fun input path => path = input ∧ ∃ target, confine base (resolve base path) = some target
    resolves := fun _ path target => target = resolve base path
    intended := fun _ target => beneath base target
    uses := fun input path target => path = input ∧ confine base (resolve base path) = some target }
  root := fun _ => base
  beneath := beneath
  directoryPolicy := by intro _ _; rfl
  externallyConstructed := fun input path => path = input
  specialResolution := fun _ path target => target ≠ path :: base
  parentTraversal := fun _ path target => ".." ∈ components path ∧ target = resolve base path
  baseRedirection := fun _ path target => rooted path = true ∧ target = resolve base path

theorem guarded_all_paths_safe (base : Location) (input : String) :
    ¬ PathTraversal (guarded base) input := by
  apply confinedResolutions_exclude_pathTraversal
  rintro request path target _ ⟨_, returned, delivered⟩ rfl
  have bound := confine_returns_beneath delivered
  unfold confine at delivered
  split at delivered
  · have equal := Option.some.inj delivered
    exact equal ▸ bound
  · cases delivered

abbrev wrongRootGuard : PathRestriction String Location Location :=
  { paths with reference := { paths.reference with
      supplied := fun input path => path = input ∧ ∃ target, confine [] (resolve root path) = some target } }

theorem checking_another_root_is_not_sufficient : PathTraversal wrongRootGuard "../secret" := by
  refine ⟨trivial, "../secret", ["secret"], ⟨?_, rfl, by decide, rfl, by decide⟩⟩
  exact ⟨rfl, ["secret"], rfl⟩

theorem string_prefix_is_not_directory_membership :
    "/sandbox".toList.isPrefixOf "/sandbox-other/secret".toList = true ∧
      PathTraversal paths "/sandbox-other/secret" := by
  refine ⟨rfl, trivial, "/sandbox-other/secret", ["secret", "sandbox-other"],
    rfl, rfl, by decide, rfl, by decide⟩

theorem relative_input_is_not_absolute_redirection : ¬ AbsolutePathTraversal paths "../secret" := by
  rintro ⟨_, path, _, escape, redirected⟩
  have equal : path = "../secret" := escape.1
  have startsAtRoot : rooted path = true := redirected.1
  rw [equal] at startsAtRoot
  cases startsAtRoot

theorem absolute_input_without_parent_is_not_relative : ¬ RelativePathTraversal paths "/secret" := by
  rintro ⟨_, path, _, escape, parent⟩
  have equal : path = "/secret" := escape.1
  have present : ".." ∈ components path := parent.1
  rw [equal] at present
  exact (by decide : ¬ ".." ∈ components "/secret") present

end CWE.PathExamples
