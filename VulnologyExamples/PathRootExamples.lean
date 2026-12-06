import Vulnology.Mod.PathRestriction
import Vulnology.Theories.DataTransform
import Vulnology.CWE.CWE40UncSharePath

/-! An explicit namespace resolver, not a Windows/POSIX filesystem emulator.
Drive and share identities are separate from directory components. Component
names here are already resource identities; filesystem case and symlink rules
must be separately refined. The slash namespace and per-drive cwd are inputs. -/
namespace CWE.RootPathExamples

open PathRootSyntax

inductive Space where
  | unix
  | drive (index : Drive)
  | share (server volume : String)
  deriving DecidableEq

structure Address where
  space : Space
  parts : PathExamples.Location
  deriving DecidableEq

structure Context where
  root : Address
  slashSpace : Space
  activeDrive : Drive
  driveCwd : Drive → PathExamples.Location

abbrev beneath (root target : Address) : Prop :=
  root.space = target.space ∧ PathExamples.beneath root.parts target.parts

instance (root target : Address) : Decidable (beneath root target) :=
  inferInstanceAs (Decidable (_ ∧ _))

def anchor (context : Context) : Anchor → Address
  | .slash => ⟨context.slashSpace, []⟩
  | .backslash => ⟨.drive context.activeDrive, []⟩
  | .drive index true => ⟨.drive index, []⟩
  | .drive index false => ⟨.drive index, context.driveCwd index⟩
  | .share server volume => ⟨.share server volume, []⟩

def follow (start : Address) (parts : List String) : Address :=
  { start with parts := parts.foldl PathExamples.advance start.parts }

theorem rooted_drive_uses_volume_root (context : Context) (drive : Drive) :
    anchor context (.drive drive true) = ⟨.drive drive, []⟩ := rfl

theorem relative_drive_uses_per_drive_cwd (context : Context) (drive : Drive) :
    anchor context (.drive drive false) = ⟨.drive drive, context.driveCwd drive⟩ := rfl

def resolve (context : Context) (input : String) : Address :=
  match PathRootSyntax.parse input with
  | some directive => follow (anchor context directive.anchor) directive.components
  | none => follow context.root (PathRootSyntax.components input.toList)

abbrev rootShift (context : Context) (path : String) (target : Address) : Prop :=
  ∃ directive, PathRootSyntax.parse path = some directive ∧ target = resolve context path ∧
    anchor context directive.anchor ≠ context.root

abbrev parentEffect (context : Context) (path : String) (target : Address) : Prop :=
  ".." ∈ PathRootSyntax.components path.toList ∧ target = resolve context path

abbrev paths (context : Context) : PathRestriction String Address Address where
  reference := {
    inScope := fun _ => True
    supplied := fun input path => path = input
    resolves := fun _ path target => target = resolve context path
    intended := fun _ target => beneath context.root target
    uses := fun input path target => path = input ∧ target = resolve context path }
  root := fun _ => context.root
  beneath := beneath
  directoryPolicy := by intro _ _; rfl
  externallyConstructed := fun input path => path = input
  specialResolution := fun _ path target => rootShift context path target ∨ parentEffect context path target
  parentTraversal := fun _ path target => parentEffect context path target
  baseRedirection := fun _ path target => rootShift context path target

abbrev inputs (context : Context) : RootedPathInput String Address Address where
  restriction := paths context
  source := id
  parseSource := PathRootSyntax.parse
  constructs := fun request source path => source = request ∧ path = source
  applied := fun request directive path target => path = request ∧
    PathRootSyntax.parse request = some directive ∧ target = resolve context path ∧
      anchor context directive.anchor ≠ context.root
  sourceBinding := fun _ _ _ _ applied => applied.2.1
  constructionBinding := fun _ _ _ _ applied => ⟨rfl, applied.1⟩
  redirectionBinding := by
    rintro request directive path target ⟨rfl, recognized, resolved, shifted⟩
    exact ⟨directive, recognized, resolved, shifted⟩

abbrev context : Context where
  root := ⟨.drive 2, ["sandbox"]⟩
  slashSpace := .drive 2
  activeDrive := 2
  driveCwd := fun index => if index = 2 then ["elsewhere"] else ["sandbox"]

theorem slash_escapes : SlashAbsolutePathTraversal (inputs context) "/secret" := by
  let directive : Prefix := ⟨.slash, ["secret"]⟩
  let target : Address := ⟨.drive 2, ["secret"]⟩
  have applied : (inputs context).applied "/secret" directive "/secret" target :=
    ⟨rfl, rfl, rfl, by decide⟩
  exact ⟨trivial, directive, "/secret", target, rfl, applied, rfl, rfl,
    Or.inl ((inputs context).redirectionBinding _ _ _ _ applied), rfl, by decide⟩

theorem backslash_escapes : BackslashAbsolutePathTraversal (inputs context) "\\secret" := by
  let directive : Prefix := ⟨.backslash, ["secret"]⟩
  let target : Address := ⟨.drive 2, ["secret"]⟩
  have applied : (inputs context).applied "\\secret" directive "\\secret" target :=
    ⟨rfl, rfl, rfl, by decide⟩
  exact ⟨trivial, directive, "\\secret", target, rfl, applied, rfl, rfl,
    Or.inl ((inputs context).redirectionBinding _ _ _ _ applied), rfl, by decide⟩

theorem rooted_drive_escapes : DriveLetterPathTraversal (inputs context) "C:\\secret" := by
  let directive : Prefix := ⟨.drive 2 true, ["secret"]⟩
  let target : Address := ⟨.drive 2, ["secret"]⟩
  have applied : (inputs context).applied "C:\\secret" directive "C:\\secret" target :=
    ⟨rfl, rfl, rfl, by decide⟩
  exact ⟨trivial, directive, "C:\\secret", target, ⟨2, true, rfl⟩, applied, rfl, rfl,
    Or.inl ((inputs context).redirectionBinding _ _ _ _ applied), rfl, by decide⟩

theorem relative_drive_escapes : DriveLetterPathTraversal (inputs context) "C:secret" := by
  let directive : Prefix := ⟨.drive 2 false, ["secret"]⟩
  let target : Address := ⟨.drive 2, ["secret", "elsewhere"]⟩
  have applied : (inputs context).applied "C:secret" directive "C:secret" target :=
    ⟨rfl, rfl, rfl, by decide⟩
  exact ⟨trivial, directive, "C:secret", target, ⟨2, false, rfl⟩, applied, rfl, rfl,
    Or.inl ((inputs context).redirectionBinding _ _ _ _ applied), rfl, by decide⟩

theorem relative_drive_uses_actual_cwd :
    resolve context "C:secret" = ⟨.drive 2, ["secret", "elsewhere"]⟩ ∧
      resolve context "C:secret" ≠ resolve context "C:\\secret" := by decide

theorem drive_letter_case_preserves_volume :
    PathRootSyntax.parse "c:secret" = PathRootSyntax.parse "C:secret" ∧
      resolve context "c:secret" = resolve context "C:secret" := by decide

theorem unc_share_escapes : UNCSharePathTraversal (inputs context) "\\\\server\\share\\secret" := by
  let directive : Prefix := ⟨.share "server" "share", ["secret"]⟩
  let target : Address := ⟨.share "server" "share", ["secret"]⟩
  have applied : (inputs context).applied "\\\\server\\share\\secret" directive "\\\\server\\share\\secret" target :=
    ⟨rfl, rfl, rfl, by decide⟩
  exact ⟨trivial, directive, "\\\\server\\share\\secret", target, ⟨"server", "share", rfl⟩,
    applied, rfl, rfl, Or.inl ((inputs context).redirectionBinding _ _ _ _ applied), rfl, by decide⟩

theorem different_volume_is_not_beneath :
    ¬ beneath context.root ⟨.drive 3, ["secret", "sandbox"]⟩ := by decide

theorem share_identity_matters :
    ¬ beneath ⟨.share "server" "one", ["sandbox"]⟩ ⟨.share "server" "two", ["secret", "sandbox"]⟩ := by decide

theorem recognized_directive_can_remain_confined :
    ¬ DriveLetterPathTraversal (inputs context) "C:\\sandbox\\secret" := by
  rintro ⟨_, _, path, target, _, _, supplied, _, _, resolved, outside⟩
  have same : path = "C:\\sandbox\\secret" := supplied
  subst path
  have actual : target = ⟨.drive 2, ["secret", "sandbox"]⟩ := resolved
  subst target
  exact outside (by decide)

theorem incomplete_unc_is_not_a_share_directive : PathRootSyntax.parse "\\\\server" = none := rfl
theorem invalid_volume_letter_is_not_recognized : PathRootSyntax.parse "1:secret" = none := rfl
theorem device_namespace_is_not_a_unc_share : PathRootSyntax.parse "\\\\?\\C:\\secret" = none := rfl

theorem incomplete_unc_cannot_establish_share_traversal :
    ¬ UNCSharePathTraversal (inputs context) "\\\\server" :=
  unrecognizedInput_excludes_rootedInputTraversal rfl _

theorem slash_is_not_backslash_root : ¬ BackslashAbsolutePathTraversal (inputs context) "/secret" := by
  intro h
  have wrong : Anchor.slash = Anchor.backslash := rootedInputTraversal_uses_recognized_anchor rfl h
  cases wrong

theorem unc_is_not_current_drive_root :
    ¬ BackslashAbsolutePathTraversal (inputs context) "\\\\server\\share\\secret" := by
  intro h
  have wrong : Anchor.share "server" "share" = Anchor.backslash :=
    rootedInputTraversal_uses_recognized_anchor rfl h
  cases wrong

theorem unprefixed_parent_is_not_drive_traversal :
    RelativePathTraversal (paths context) "../secret" ∧
      ¬ DriveLetterPathTraversal (inputs context) "../secret" := by
  refine ⟨⟨trivial, "../secret", ⟨.drive 2, ["secret"]⟩,
    ⟨rfl, rfl, Or.inr ⟨by decide, rfl⟩, rfl, by decide⟩, by decide, rfl⟩, ?_⟩
  rintro ⟨_, directive, path, target, _, applied, _⟩
  have impossible := (inputs context).sourceBinding "../secret" directive path target applied
  cases impossible

abbrev literalPaths : PathRestriction String Address Address where
  reference := {
    inScope := fun _ => True
    supplied := fun input path => path = input
    resolves := fun _ path target => target = ⟨context.root.space, path :: context.root.parts⟩
    intended := fun _ target => beneath context.root target
    uses := fun _ _ _ => False }
  root := fun _ => context.root
  beneath := beneath
  directoryPolicy := by intro _ _; rfl
  externallyConstructed := fun input path => path = input
  specialResolution := fun _ _ _ => False
  parentTraversal := fun _ _ _ => False
  baseRedirection := fun _ _ _ => False

abbrev literalInputs : RootedPathInput String Address Address where
  restriction := literalPaths
  source := id
  parseSource := PathRootSyntax.parse
  constructs := fun request source path => source = request ∧ path = source
  applied := fun _ _ _ _ => False
  sourceBinding := fun _ _ _ _ impossible => False.elim impossible
  constructionBinding := fun _ _ _ _ impossible => False.elim impossible
  redirectionBinding := fun _ _ _ _ impossible => False.elim impossible

theorem lexical_backslash_is_not_a_root_effect :
    PathRootSyntax.parse "\\secret" = some ⟨.backslash, ["secret"]⟩ ∧
      ¬ BackslashAbsolutePathTraversal literalInputs "\\secret" := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, _, _, _, _, applied, _⟩
  exact applied

def select (root target : Address) : Option Address :=
  DataTransform.transformThenValidate id (beneath root) target

theorem select_returns_beneath {root target returned : Address}
    (delivered : select root target = some returned) : beneath root returned :=
  DataTransform.transformThenValidate_returns_valid delivered

abbrev guardedPaths (context : Context) : PathRestriction String Address Address :=
  { paths context with reference := { (paths context).reference with
      supplied := fun input path => path = input ∧
        select context.root (resolve context path) = some (resolve context path) } }

abbrev guardedInputs (context : Context) : RootedPathInput String Address Address :=
  { inputs context with restriction := guardedPaths context }

theorem guarded_all_paths_safe (context : Context) (input : String) :
    ¬ PathTraversal (guardedPaths context) input := by
  apply confinedResolutions_exclude_pathTraversal
  rintro request path target _ ⟨_, delivered⟩ rfl
  exact select_returns_beneath delivered

theorem guarded_all_directive_forms_safe (context : Context) (input : String) :
    ¬ SlashAbsolutePathTraversal (guardedInputs context) input ∧
      ¬ BackslashAbsolutePathTraversal (guardedInputs context) input ∧
        ¬ DriveLetterPathTraversal (guardedInputs context) input ∧
          ¬ UNCSharePathTraversal (guardedInputs context) input := by
  have safe := guarded_all_paths_safe context input
  exact ⟨safePathRestriction_excludes_rootedInputTraversal safe _,
    safePathRestriction_excludes_rootedInputTraversal safe _,
    safePathRestriction_excludes_rootedInputTraversal safe _,
    safePathRestriction_excludes_rootedInputTraversal safe _⟩

abbrev componentOnlyPaths : PathRestriction String Address Address :=
  { paths context with reference := { (paths context).reference with
      supplied := fun input path => path = input ∧
        PathExamples.confine context.root.parts (resolve context path).parts = some (resolve context path).parts } }

abbrev componentOnlyInputs : RootedPathInput String Address Address :=
  { inputs context with restriction := componentOnlyPaths }

theorem component_guard_misses_other_volume : DriveLetterPathTraversal componentOnlyInputs "D:secret" := by
  let directive : Prefix := ⟨.drive 3 false, ["secret"]⟩
  let target : Address := ⟨.drive 3, ["secret", "sandbox"]⟩
  have applied : componentOnlyInputs.applied "D:secret" directive "D:secret" target :=
    ⟨rfl, rfl, rfl, by decide⟩
  exact ⟨trivial, directive, "D:secret", target, ⟨3, false, rfl⟩, applied, ⟨rfl, rfl⟩, rfl,
    Or.inl (componentOnlyInputs.redirectionBinding _ _ _ _ applied), rfl, by decide⟩

end CWE.RootPathExamples
