import Vulnology.Mod.ReferenceResolution
import Vulnology.Theories.DataTransform
import Vulnology.CWE.LinkSnapshot

namespace CWE.LinkExamples

open LinkSnapshot

def snapshot : Snapshot String Nat Nat where
  entries name :=
    if name = "symbolic" then some (.link 0)
    else if name = "hard" then some (.link 1)
    else if name = "shortcut.lnk" then some (.link 2)
    else if name = "junction" then some (.link 3)
    else if name = "mount" then some (.link 4)
    else if name = "safe-link" then some (.link 5)
    else if name = "cycle" then some (.link 6)
    else if name = "chain" then some (.link 7)
    else if name = "dangling" then some (.link 8)
    else if name = "safe.lnk" then some (.link 9)
    else if name = "outside" ∨ name = "ordinary.lnk" then some (.file 1)
    else if name = "safe" then some (.file 0)
    else none
  destination
    | 0 => .symbolic "outside"
    | 1 => .hard 1
    | 2 => .shortcut "outside"
    | 3 => .junction "outside"
    | 4 => .mountPoint "outside"
    | 5 => .symbolic "safe"
    | 6 => .symbolic "cycle"
    | 7 => .symbolic "hard"
    | 8 => .symbolic "missing"
    | _ => .shortcut "safe"

abbrev Result := Resolution String Nat Nat

/-- Check the exact result that will be used, retaining its resolution trace. -/
def select (allowed : Nat → Bool) (resolved : Option Result) : Option Result :=
  resolved.bind (DataTransform.transformThenValidate id (fun result => allowed result.target = true))

theorem select_returns_allowed {allowed : Nat → Bool} {resolved : Option Result} {returned : Result}
    (delivered : select allowed resolved = some returned) : allowed returned.target = true := by
  cases resolved with
  | none => contradiction
  | some result =>
    exact DataTransform.transformThenValidate_returns_valid
      (valid := fun (value : Result) => allowed value.target = true) (input := result) delivered

theorem select_allow_all (resolved : Option Result) : select (fun _ => true) resolved = resolved := by
  cases resolved <;> rfl

def model (platform : LinkAccess.Platform) (follows : LinkAccess.Kind → Bool)
    (allowed : Nat → Bool) (completed : Bool) : LinkAccess String String Nat Nat where
  reference := {
    inScope := fun _ => True
    supplied := fun request name => name = request
    resolves := fun _ name target => ∃ result, resolve snapshot follows 8 name = some result ∧ result.target = target
    intended := fun _ target => target = 0
    uses := fun _ name target => completed = true ∧
      ∃ result, select allowed (resolve snapshot follows 8 name) = some result ∧ result.target = target
  }
  platform := fun _ => platform
  kind := fun _ link => (snapshot.destination link).kind
  entryAt := fun _ name link => snapshot.entries name = some (.link link)
  traverses := fun _ original location link target => ∃ result,
    resolve snapshot follows 8 original = some result ∧ (location, link) ∈ result.trace ∧ result.target = target
  traceBinding := by
    rintro _ _ _ _ _ ⟨result, resolved, member, _⟩
    exact resolve_trace_entries resolved _ member
  resolutionBinding := by
    rintro _ _ _ _ _ ⟨result, resolved, _, target⟩
    exact ⟨result, resolved, target⟩
  attempts := fun _ name target =>
    ∃ result, select allowed (resolve snapshot follows 8 name) = some result ∧ result.target = target
  useBinding := fun _ _ _ h => h.2

def allLinks : LinkAccess.Kind → Bool := fun _ => true
def noSymbolic : LinkAccess.Kind → Bool := fun kind => kind != .symbolic
def noShortcuts : LinkAccess.Kind → Bool := fun kind => kind != .shortcut
def noFollowing : LinkAccess.Kind → Bool := fun _ => false
def allowed (target : Nat) : Bool := decide (target = 0)

abbrev unguarded (platform : LinkAccess.Platform) (follows := allLinks) (completed := true) :=
  model platform follows (fun _ => true) completed

abbrev guarded (platform : LinkAccess.Platform) (follows := allLinks) (completed := true) :=
  model platform follows allowed completed

theorem attempt_witness {platform : LinkAccess.Platform} {follows : LinkAccess.Kind → Bool}
    {completed : Bool} {request location : String} {link : Nat} {result : Result}
    {classifies : LinkAccess.Platform → LinkAccess.Kind → Prop}
    (resolved : resolve snapshot follows 8 request = some result) (member : (location, link) ∈ result.trace)
    (classified : classifies platform (snapshot.destination link).kind) (outside : result.target ≠ 0) :
    (unguarded platform follows completed).Failure classifies
      (unguarded platform follows completed).attempts request := by
  refine ⟨trivial, request, location, link, result.target, rfl, ?_, ?_, classified, outside⟩
  · exact ⟨result, (select_allow_all _).trans resolved, rfl⟩
  · exact ⟨result, resolved, member, rfl⟩

theorem unix_hard_link : UnixHardLinkAccess (unguarded .unix) "hard" := by
  apply attempt_witness (result := ⟨1, [("hard", 1)]⟩) (location := "hard") (link := 1)
  · rfl
  · simp
  · exact ⟨rfl, rfl⟩
  · decide

theorem windows_hard_link : WindowsHardLinkAccess (unguarded .windows) "hard" := by
  apply attempt_witness (result := ⟨1, [("hard", 1)]⟩) (location := "hard") (link := 1)
  · rfl
  · simp
  · exact ⟨rfl, rfl⟩
  · decide

theorem windows_shortcut : WindowsShortcutFollowing (unguarded .windows) "shortcut.lnk" := by
  apply attempt_witness (result := ⟨1, [("shortcut.lnk", 2)]⟩) (location := "shortcut.lnk") (link := 2)
  · rfl
  · simp
  · exact ⟨rfl, rfl⟩
  · decide

theorem junction_operation : JunctionMountPointOperation (unguarded .windows) "junction" := by
  apply linkFailure_weaken (operation := (unguarded .windows).attempts)
    (fun _ _ h => h) (fun _ _ h => ⟨rfl, h⟩)
  apply attempt_witness (result := ⟨1, [("junction", 3)]⟩) (location := "junction") (link := 3)
  · rfl
  · simp
  · exact ⟨rfl, Or.inl rfl⟩
  · decide

theorem mount_point_operation : JunctionMountPointOperation (unguarded .windows) "mount" := by
  apply linkFailure_weaken (operation := (unguarded .windows).attempts)
    (fun _ _ h => h) (fun _ _ h => ⟨rfl, h⟩)
  apply attempt_witness (result := ⟨1, [("mount", 4)]⟩) (location := "mount") (link := 4)
  · rfl
  · simp
  · exact ⟨rfl, Or.inr rfl⟩
  · decide

theorem intermediate_hard_link : UnixHardLinkAccess (unguarded .unix) "chain" := by
  apply attempt_witness (result := ⟨1, [("chain", 7), ("hard", 1)]⟩) (location := "hard") (link := 1)
  · rfl
  · simp
  · exact ⟨rfl, rfl⟩
  · decide

theorem no_symbolic_switch_misses_hard_link : UnixHardLinkAccess (unguarded .unix noSymbolic) "hard" := by
  apply attempt_witness (result := ⟨1, [("hard", 1)]⟩) (location := "hard") (link := 1)
  · rfl
  · simp
  · exact ⟨rfl, rfl⟩
  · decide

theorem no_following_still_has_hard_link : WindowsHardLinkAccess (unguarded .windows noFollowing) "hard" := by
  apply attempt_witness (result := ⟨1, [("hard", 1)]⟩) (location := "hard") (link := 1)
  · rfl
  · simp
  · exact ⟨rfl, rfl⟩
  · decide

theorem failed_os_access_still_attempted : ImproperLinkResolution (unguarded .unix allLinks false) "symbolic" := by
  apply attempt_witness (result := ⟨1, [("symbolic", 0)]⟩) (location := "symbolic") (link := 0)
  · rfl
  · simp
  · trivial
  · decide

theorem failed_os_access_is_not_used : ¬ IncorrectlyResolvedReference (unguarded .unix allLinks false).reference "symbolic" := by
  rintro ⟨_, _, _, _, _, used, _⟩
  exact Bool.noConfusion used.1

/-- Classifiers must be supported by an entry actually seen in this trace. -/
theorem trace_excludes_failure {platform : LinkAccess.Platform} {follows : LinkAccess.Kind → Bool}
    {allow : Nat → Bool} {completed : Bool} {request : String} {result : Result}
    {classifies : LinkAccess.Platform → LinkAccess.Kind → Prop}
    {operation : String → String → Nat → Prop}
    (resolved : resolve snapshot follows 8 request = some result)
    (excluded : ∀ step ∈ result.trace, ¬ classifies platform (snapshot.destination step.2).kind) :
    ¬ (model platform follows allow completed).Failure classifies operation request := by
  rintro ⟨_, original, location, link, _, supplied, _, ⟨actual, resolution, member, _⟩, classified, _⟩
  cases supplied
  have same := Option.some.inj (resolved.symm.trans resolution)
  cases same
  exact excluded _ member classified

theorem unix_is_not_windows : ¬ WindowsHardLinkAccess (unguarded .unix) "hard" := by
  apply trace_excludes_failure (result := ⟨1, [("hard", 1)]⟩) rfl
  intro step member classified
  exact LinkAccess.Platform.noConfusion classified.1

theorem symbolic_is_not_hard : ¬ UnixHardLinkAccess (unguarded .unix) "symbolic" := by
  apply trace_excludes_failure (result := ⟨1, [("symbolic", 0)]⟩) rfl
  intro step member
  simp only [List.mem_singleton] at member
  cases member
  decide

theorem hard_is_not_shortcut : ¬ WindowsShortcutFollowing (unguarded .windows) "hard" := by
  apply trace_excludes_failure (result := ⟨1, [("hard", 1)]⟩) rfl
  intro step member
  simp only [List.mem_singleton] at member
  cases member
  decide

theorem ordinary_lnk_is_not_link : ¬ ImproperLinkResolution (unguarded .windows) "ordinary.lnk" := by
  apply trace_excludes_failure (result := ⟨1, []⟩) rfl
  simp

theorem ordinary_lnk_can_still_be_unintended :
    IncorrectlyResolvedReference (unguarded .windows).reference "ordinary.lnk" := by
  refine ⟨trivial, "ordinary.lnk", 1, rfl, ?_, ?_, (by decide : (1 : Nat) ≠ 0)⟩
  · exact ⟨⟨1, []⟩, rfl, rfl⟩
  · exact ⟨rfl, ⟨1, []⟩, rfl, rfl⟩

theorem unresolved_excludes_attempt {platform : LinkAccess.Platform} {follows : LinkAccess.Kind → Bool}
    {allow : Nat → Bool} {completed : Bool} {request : String}
    (unresolved : resolve snapshot follows 8 request = none) :
    ¬ ImproperLinkResolution (model platform follows allow completed) request := by
  rintro ⟨_, original, _, _, _, supplied, ⟨result, selected, _⟩, _⟩
  cases supplied
  change select allow (resolve snapshot follows 8 _) = some result at selected
  rw [unresolved] at selected
  contradiction

theorem shortcut_api_may_refuse_following :
    ¬ WindowsShortcutFollowing (unguarded .windows noShortcuts) "shortcut.lnk" :=
  fun h => unresolved_excludes_attempt (by rfl) (windowsShortcut_implies_improperLinkResolution h)

theorem cycle_is_unresolved : ¬ ImproperLinkResolution (unguarded .unix) "cycle" :=
  unresolved_excludes_attempt (by rfl)

theorem dangling_is_unresolved : ¬ ImproperLinkResolution (unguarded .unix) "dangling" :=
  unresolved_excludes_attempt (by rfl)

theorem guarded_all_attempts_intended (platform follows completed request name target)
    (attempted : (guarded platform follows completed).attempts request name target) :
    (guarded platform follows completed).reference.intended request target := by
  rcases attempted with ⟨result, selected, same⟩
  have checked := select_returns_allowed selected
  simpa [allowed, same] using checked

theorem guarded_all_links_safe (platform follows completed request) :
    ¬ ImproperLinkResolution (guarded platform follows completed) request :=
  intendedLinkOperations_exclude_failure (guarded_all_attempts_intended platform follows completed)
    (fun _ _ => True) request

theorem guarded_all_forms_safe (platform follows completed request) :
    ¬ UnixHardLinkAccess (guarded platform follows completed) request ∧
    ¬ WindowsHardLinkAccess (guarded platform follows completed) request ∧
    ¬ WindowsShortcutFollowing (guarded platform follows completed) request ∧
    ¬ JunctionMountPointOperation (guarded platform follows completed) request := by
  have safe := guarded_all_links_safe platform follows completed request
  exact ⟨fun h => safe (unixHardLink_implies_improperLinkResolution h),
    fun h => safe (windowsHardLink_implies_improperLinkResolution h),
    fun h => safe (windowsShortcut_implies_improperLinkResolution h),
    fun h => safe (junctionMountPoint_implies_improperLinkResolution h)⟩

theorem confined_link_has_no_defect : ¬ ImproperLinkResolution (unguarded .unix) "safe-link" := by
  rintro ⟨_, original, _, _, target, supplied, _, ⟨result, resolved, _, same⟩, _, outside⟩
  cases supplied
  have actual : result = ⟨0, [("safe-link", 5)]⟩ := Option.some.inj resolved.symm
  cases actual
  exact outside same.symm

theorem checked_resource_cannot_be_substituted :
    select allowed (some ⟨1, [("hard", 1)]⟩) = none := rfl

theorem no_attempt_means_no_link_defect :
    ¬ ImproperLinkResolution (model .windows allLinks (fun _ => false) true) "hard" := by
  rintro ⟨_, original, _, _, _, _, ⟨result, selected, _⟩, _⟩
  have checked := select_returns_allowed selected
  exact Bool.noConfusion checked

theorem failed_junction_is_not_opened :
    ¬ JunctionMountPointOperation (unguarded .windows allLinks false) "junction" := by
  rintro ⟨_, _, _, _, _, _, used, _⟩
  exact Bool.noConfusion used.1

end CWE.LinkExamples
