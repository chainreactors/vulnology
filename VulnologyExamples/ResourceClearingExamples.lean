import Vulnology.Mod.ResourceClearingProperties

namespace CWE.ResourceClearingExamples

open ResourceClearingRuntime

def secret : Command := .acquire 1 (some 1) 0 3 [7,8,9]
def moveCommands : List Command := [secret,.resize 1 10 4]
def readCommands : List Command := moveCommands ++ [.read 1 0,.read 1 1,.read 1 2]
def reuseCommands : List Command := [secret,.release 1,.acquire 2 (some 2) 0 3 [9],.read 2 1]
def old : Snapshot := ⟨0,1,3,1,[7,8,9],true,true⟩
def replacement : Snapshot := ⟨10,2,4,1,[7,8,9,0],true,true⟩
def movingCall : Call := ⟨1,old,10,4⟩
def movingBoundary : Boundary := ⟨3,{old with live := false},0⟩
def clearedBoundary : Boundary := ⟨3,{old with words := [0,0,0],live := false},0⟩
def firstCellProgram : Program := {secure with clear := .firstCells 1}
def partialBoundary : Boundary := ⟨3,{old with words := [0,8,9],live := false},0⟩

theorem moving_trace : (execution moving referencePolicy moveCommands).state.trace =
    [.acquired old,.realloc movingCall,.acquired replacement,.released movingBoundary,
      .resized (pointer 0 1 3) (pointer 10 2 4) .movingRealloc] := rfl

theorem manual_trace : (execution secure referencePolicy moveCommands).state.trace =
    [.acquired old,.acquired replacement,.cleared 1 0 [7,8,9] [0,0,0],.released clearedBoundary,
      .resized (pointer 0 1 3) (pointer 10 2 4) .manual] := rfl

theorem partial_trace : (execution firstCellProgram referencePolicy moveCommands).state.trace =
    [.acquired old,.acquired replacement,.cleared 1 0 [7,8,9] [0,8,9],.released partialBoundary,
      .resized (pointer 0 1 3) (pointer 10 2 4) .manual] := rfl

theorem actual_sensitive_call (program commands call information)
    (present : Event.realloc call ∈ (execution program referencePolicy commands).state.trace)
    (contains : information ∈ call.original.words)
    (sensitive : sensitivity referencePolicy information = .ok true)
    (heap : call.original.heap = true) :
    SensitiveHeapBufferReallocation (reallocationModel program referencePolicy commands) call.occurrence := by
  have actual : calledAt (execution program referencePolicy commands).state call.occurrence call.original :=
    ⟨call,present,rfl,rfl⟩
  exact ⟨call.original,information,⟨⟨call.original,actual⟩,actual,contains,sensitive⟩,heap,actual⟩

theorem actual_sensitive_release (program commands boundary information)
    (present : Event.released boundary ∈ (execution program referencePolicy commands).state.trace)
    (contains : information ∈ boundary.resource.words)
    (sensitive : sensitivity referencePolicy information = .ok true)
    (remove : authorization referencePolicy boundary.nextControl information = .ok false) :
    SensitiveInformationNotClearedBeforeReuse (clearingModel program referencePolicy commands) boundary.occurrence := by
  have actual : releasedAt (execution program referencePolicy commands).state boundary.occurrence boundary.resource :=
    ⟨boundary,present,rfl,rfl⟩
  exact ⟨boundary.resource,information,⟨⟨boundary.resource,actual⟩,actual,contains,sensitive⟩,
    Or.inl actual,⟨boundary,present,rfl,rfl,remove⟩⟩

theorem actual_moving_realloc_244 :
    SensitiveHeapBufferReallocation (reallocationModel moving referencePolicy moveCommands) 1 := by
  apply actual_sensitive_call moving moveCommands movingCall 7
  · rw [moving_trace]; simp
  · decide
  · rfl
  · rfl

theorem actual_moving_release_226_without_read :
    SensitiveInformationNotClearedBeforeReuse (clearingModel moving referencePolicy moveCommands) 3 ∧
    readValues (execution moving referencePolicy moveCommands).state = [] := by
  refine ⟨?_,rfl⟩
  apply actual_sensitive_release moving moveCommands movingBoundary 7
  · rw [moving_trace]; simp
  · decide
  · rfl
  · rfl

theorem manual_copy_clear_release_excludes_226 (occurrence : Nat) :
    ¬ SensitiveInformationNotClearedBeforeReuse (clearingModel secure referencePolicy moveCommands) occurrence := by
  apply public_boundaries_exclude_226
  intro boundary present information contains
  have same : boundary = clearedBoundary := by simpa [manual_trace] using present
  subst boundary
  have zero : information = 0 := by simpa [clearedBoundary] using contains
  subst information
  change Except.ok false ≠ Except.ok true
  intro impossible
  cases impossible

theorem manual_move_is_not_realloc_244 (occurrence : Nat) :
    ¬ SensitiveHeapBufferReallocation (reallocationModel secure referencePolicy moveCommands) occurrence := by
  apply no_realloc_event_excludes_244
  intro call
  rw [manual_trace]
  simp

theorem partial_clearing_leaves_actual_sensitive_tail :
    SensitiveInformationNotClearedBeforeReuse (clearingModel firstCellProgram referencePolicy moveCommands) 3 ∧
    wordsAt (execution firstCellProgram referencePolicy moveCommands).state 0 = some [0,8,9] := by
  refine ⟨?_,rfl⟩
  apply actual_sensitive_release firstCellProgram moveCommands partialBoundary 8
  · rw [partial_trace]; simp
  · decide
  · rfl
  · rfl

theorem real_copy_preserves_legitimate_data :
    let actual := execution secure referencePolicy readCommands
    actual.error = none ∧ readValues actual.state = [7,8,9] ∧
    wordsAt actual.state 0 = some [0,0,0] ∧ wordsAt actual.state 10 = some [7,8,9,0] ∧
    actual.state.heap.nextLifetime = 3 ∧ actual.state.heap.audit.length = 6 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem every_supported_size_really_moves (size : Nat) (supported : size ∈ [1,2,3,4]) :
    let actual := execution secure referencePolicy
      [.acquire 1 (some 1) 0 size (List.replicate size 7),.resize 1 10 4]
    actual.error = none ∧ wordsAt actual.state 0 = some (List.replicate size 0) ∧
    wordsAt actual.state 10 = some (List.replicate size 7 ++ List.replicate (4-size) 0) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at supported
  rcases supported with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

theorem clear_before_copy_is_a_false_repair :
    let actual := execution {secure with resize := .clearThenCopy} referencePolicy readCommands
    actual.error = none ∧ readValues actual.state = [0,0,0] ∧
    wordsAt actual.state 10 = some [0,0,0,0] := ⟨rfl,rfl,rfl⟩

theorem actual_short_write_reuse_exposes_tail :
    let actual := execution secure referencePolicy reuseCommands
    actual.error = none ∧ wordsAt actual.state 0 = some [9,8,9] ∧ readValues actual.state = [8] ∧
    actual.state.heap.nextLifetime = 3 ∧ actual.state.heap.resources.length = 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem short_reuse_has_actual_226 :
    SensitiveInformationNotClearedBeforeReuse (clearingModel secure referencePolicy reuseCommands) 1 := by
  apply actual_sensitive_release secure reuseCommands ⟨1,{old with live := false},0⟩ 8
  · change Event.released _ ∈ [.acquired old,.released ⟨1,{old with live := false},0⟩,
        .acquired ⟨0,2,3,2,[9,8,9],true,true⟩,.read ⟨0,2,3,2,[9,8,9],true,true⟩ 1 8]
    simp
  · decide
  · rfl
  · rfl

theorem alias_clearing_changes_real_same_lifetime :
    let actual := execution secure referencePolicy [secret,.alias 1 2,.clear 1,.read 2 0]
    actual.error = none ∧ readValues actual.state = [0] ∧ wordsAt actual.state 0 = some [0,0,0] :=
  ⟨rfl,rfl,rfl⟩

theorem pointer_clearing_does_not_clear_storage :
    let actual := execution {secure with clear := .pointerOnly} referencePolicy
      [secret,.alias 1 2,.clear 1,.read 2 0,.release 2]
    actual.error = none ∧ readValues actual.state = [7] ∧ wordsAt actual.state 0 = some [7,8,9] :=
  ⟨rfl,rfl,rfl⟩

theorem late_new_block_clear_cannot_clear_old_block :
    let actual := execution moving referencePolicy (moveCommands ++ [.clear 1])
    actual.error = none ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    wordsAt actual.state 10 = some [0,0,0,0] := ⟨rfl,rfl,rfl⟩

def inPlaceCommands : List Command := [secret,.resize 1 0 4]
def inPlaceCall : Call := ⟨1,old,0,4⟩
theorem in_place_trace : (execution inPlace referencePolicy inPlaceCommands).state.trace =
    [.acquired old,.realloc inPlaceCall,.acquired ⟨0,2,4,1,[7,8,9,0],true,true⟩,
      .resized (pointer 0 1 3) (pointer 0 2 4) .inPlaceRealloc] := rfl

theorem actual_in_place_realloc_244 :
    SensitiveHeapBufferReallocation (reallocationModel inPlace referencePolicy inPlaceCommands) 1 := by
  apply actual_sensitive_call inPlace inPlaceCommands inPlaceCall 7
  · rw [in_place_trace]; simp
  · decide
  · rfl
  · rfl

theorem reserved_in_place_is_not_reuse_226 (occurrence : Nat) :
    ¬ SensitiveInformationNotClearedBeforeReuse (clearingModel inPlace referencePolicy inPlaceCommands) occurrence := by
  apply no_release_event_excludes_226
  intro boundary
  rw [in_place_trace]
  simp

theorem same_address_realloc_invalidates_old_alias :
    let actual := execution inPlace referencePolicy [secret,.alias 1 2,.resize 1 0 4,.read 2 0]
    actual.error = some (.heap .staleLifetime) ∧ actual.state.heap.nextLifetime = 3 ∧
    wordsAt actual.state 0 = some [7,8,9,0] := ⟨rfl,rfl,rfl⟩

def failedCommands : List Command :=
  [secret,.acquire 2 (some 1) 10 4 [],.resize 1 10 4,.clear 1]
def failedCall : Call := ⟨2,old,10,4⟩
theorem failed_trace : (execution moving referencePolicy failedCommands).state.trace =
    [.acquired old,.acquired ⟨10,2,4,1,[0,0,0,0],true,true⟩,
      .realloc failedCall,.failed (.heap .addressInUse)] := rfl

theorem actual_failed_allocator_still_called_realloc_244 :
    SensitiveHeapBufferReallocation (reallocationModel moving referencePolicy failedCommands) 2 := by
  apply actual_sensitive_call moving failedCommands failedCall 7
  · rw [failed_trace]; simp
  · decide
  · rfl
  · rfl

theorem failed_allocator_is_not_a_release_226 (occurrence : Nat) :
    ¬ SensitiveInformationNotClearedBeforeReuse (clearingModel moving referencePolicy failedCommands) occurrence := by
  apply no_release_event_excludes_226
  intro boundary
  rw [failed_trace]
  simp

theorem failed_allocator_retains_heap_error_and_stops :
    let actual := execution moving referencePolicy failedCommands
    actual.error = some (.heap .addressInUse) ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    actual.state.heap.resources.length = 2 ∧ actual.state.heap.audit.length = 3 ∧
    actual.state.errors = [.heap .addressInUse] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem unknown_clear_retains_allocated_copy :
    let actual := execution {secure with clear := .unknown} referencePolicy moveCommands
    actual.error = some .unknownClearBehavior ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    wordsAt actual.state 10 = some [7,8,9,0] ∧ actual.state.heap.resources.length = 2 ∧
    actual.state.errors = [.unknownClearBehavior] ∧ (boundaries actual.state).length = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unknown_policy_and_identity_are_retained :
    (evaluate moving ⟨921,none,some moveCommands⟩).error = some .unknownPolicy ∧
    (execution moving {referencePolicy with pool := none} moveCommands).error = some .unknownPool ∧
    (calls (execution moving {referencePolicy with pool := none} moveCommands).state).length = 0 ∧
    (execution moving referencePolicy [.acquire 1 none 0 3 [7,8,9]]).error = some .unknownActor :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem unknown_or_ambiguous_sensitivity_is_not_public :
    (execution moving {referencePolicy with sensitivity := none} moveCommands).error = some .unknownSensitivity ∧
    (execution moving {referencePolicy with sensitivity := some [(7,true),(7,true)]} moveCommands).error =
      some .ambiguousSensitivity ∧
    (calls (execution moving {referencePolicy with sensitivity := none} moveCommands).state).length = 0 :=
  ⟨rfl,rfl,rfl⟩

theorem unknown_release_approval_is_not_denial :
    let policy := { referencePolicy with
      authorization := some (([0,7,8,9] : List Int).map fun word => ((1,word),true)) }
    (execution moving policy moveCommands).error = some .unknownAuthorization ∧
    (calls (execution moving policy moveCommands).state).length = 0 ∧
    wordsAt (execution moving policy moveCommands).state 0 = some [7,8,9] := ⟨rfl,rfl,rfl⟩

/-- Generic 226 retains the hardware/state-transition branch. This host
contract is not claimed as a concrete hardware-source interpreter. -/
def criticalModel : ResourceClearing Unit Unit (List Int) Int where
  content := {
    inScope := fun _ => True
    produced := fun _ words => words = [7]
    contains := fun words information => information ∈ words
    sensitive := fun information => information = 7 }
  resource := fun _ => ()
  releasedForReuse := fun _ _ => False
  criticalTransition := fun _ words => words = [7]
  mustRemove := fun _ _ information => information = 7

theorem critical_transition_226_without_release :
    SensitiveInformationNotClearedBeforeReuse criticalModel () :=
  ⟨[7],7,⟨trivial,rfl,by change 7 ∈ ([7] : List Int); decide,rfl⟩,Or.inr rfl,rfl⟩

theorem actual_moving_alignment_implies_226 :
    ∃ occurrence, SensitiveInformationNotClearedBeforeReuse
      (clearingModel moving referencePolicy moveCommands) occurrence := by
  apply movingReallocationResidual_implies_226 (r := reallocationModel moving referencePolicy moveCommands)
    (call := 1) ?_ actual_moving_realloc_244
  intro original information content _ _
  obtain ⟨_,⟨call,present,_,same⟩,contains,sensitive⟩ := content
  have actualCall : call = movingCall := by simpa [moving_trace] using present
  subst call
  subst original
  change information ∈ old.words at contains
  have presentRelease : Event.released movingBoundary ∈ (execution moving referencePolicy moveCommands).state.trace := by
    rw [moving_trace]; simp
  have actual : releasedAt (execution moving referencePolicy moveCommands).state 3 movingBoundary.resource :=
    ⟨movingBoundary,presentRelease,rfl,rfl⟩
  have required : authorization referencePolicy movingBoundary.nextControl information = .ok false := by
    have choices : information = 7 ∨ information = 8 ∨ information = 9 := by simpa [movingCall,old] using contains
    rcases choices with rfl | rfl | rfl
    · rfl
    · rfl
    · change Except.ok false = Except.ok true at sensitive
      cases sensitive
  exact ⟨3,movingBoundary.resource,rfl,
    ⟨⟨movingBoundary.resource,actual⟩,actual,contains,sensitive⟩,
    actual,⟨movingBoundary,presentRelease,rfl,rfl,required⟩⟩

def twoCellProgram : Program := {secure with clear := .firstCells 2}
def twoCellBoundary : Boundary := ⟨3,{old with words := [0,0,9],live := false},0⟩
theorem partial_clear_can_remove_every_sensitive_value (occurrence : Nat) :
    ¬ SensitiveInformationNotClearedBeforeReuse (clearingModel twoCellProgram referencePolicy moveCommands) occurrence := by
  apply public_boundaries_exclude_226
  intro boundary present information contains
  have trace : (execution twoCellProgram referencePolicy moveCommands).state.trace =
      [.acquired old,.acquired replacement,.cleared 1 0 [7,8,9] [0,0,9],.released twoCellBoundary,
        .resized (pointer 0 1 3) (pointer 10 2 4) .manual] := rfl
  have same : boundary = twoCellBoundary := by simpa [trace] using present
  subst boundary
  have choices : information = 0 ∨ information = 9 := by simpa [twoCellBoundary] using contains
  rcases choices with rfl | rfl <;> (change Except.ok false ≠ Except.ok true; intro impossible; cases impossible)

def freeCommands : List Command := [secret,.release 1]
theorem ordinary_free_is_226_but_not_244 :
    SensitiveInformationNotClearedBeforeReuse (clearingModel secure referencePolicy freeCommands) 1 ∧
    ∀ occurrence, ¬ SensitiveHeapBufferReallocation (reallocationModel secure referencePolicy freeCommands) occurrence := by
  constructor
  · apply actual_sensitive_release secure freeCommands ⟨1,{old with live := false},0⟩ 7
    · change Event.released _ ∈ [.acquired old,.released ⟨1,{old with live := false},0⟩]; simp
    · decide
    · rfl
    · rfl
  · apply no_realloc_event_excludes_244
    intro call
    change Event.realloc call ∉ [.acquired old,.released ⟨1,{old with live := false},0⟩]
    simp

theorem clearing_a_released_alias_is_a_real_error :
    let actual := execution moving referencePolicy [secret,.alias 1 2,.resize 1 10 4,.clear 2]
    actual.error = some (.heap .released) ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    wordsAt actual.state 10 = some [7,8,9,0] ∧ actual.state.errors = [.heap .released] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem elided_clear_is_not_an_actual_overwrite :
    let actual := execution {secure with clear := .elided} referencePolicy moveCommands
    actual.error = none ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    wordsAt actual.state 10 = some [7,8,9,0] := ⟨rfl,rfl,rfl⟩

theorem oversized_clear_is_not_silently_clamped :
    let actual := execution {secure with clear := .firstCells 4} referencePolicy [secret,.clear 1]
    actual.error = some .oversizedClear ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    actual.state.errors = [.oversizedClear] := ⟨rfl,rfl,rfl⟩

end CWE.ResourceClearingExamples
