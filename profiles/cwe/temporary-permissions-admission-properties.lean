/-! General state and transcript laws for prospective admission. These quantify
over arbitrary states, first failures and complete previous frame histories. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

def ProspectiveExtension (before after : State) : Prop :=
  after.snapshot = before.snapshot ∧ after.commandIndex = before.commandIndex ∧
    ∃ suffix, after.frames = before.frames ++ suffix ∧
      ∀ frame ∈ suffix, ∃ observation, frame.effect = .planned observation

def PlanOnly (operation : Action Value) : Prop :=
  ∀ before, ProspectiveExtension before (StateT.run (ExceptT.run operation) before).2

private theorem prospective_refl (state : State) : ProspectiveExtension state state := by
  exact ⟨rfl, rfl, [], by simp, by simp⟩

private theorem prospective_trans {before middle after : State}
    (first : ProspectiveExtension before middle) (second : ProspectiveExtension middle after) :
    ProspectiveExtension before after := by
  rcases first with ⟨snapshotFirst, commandFirst, left, framesFirst, plannedFirst⟩
  rcases second with ⟨snapshotSecond, commandSecond, right, framesSecond, plannedSecond⟩
  refine ⟨snapshotSecond.trans snapshotFirst, commandSecond.trans commandFirst,
    left ++ right, ?_, ?_⟩
  · rw [framesSecond, framesFirst, List.append_assoc]
  · intro frame present
    rcases List.mem_append.mp present with present | present
    · exact plannedFirst frame present
    · exact plannedSecond frame present

private theorem run_bind (operation : Action Value) (continuation : Value → Action Another)
    (before : State) :
    StateT.run (ExceptT.run (operation >>= continuation)) before =
      (let (result, middle) := StateT.run (ExceptT.run operation) before
       match result with
       | .error reason => ((Except.error reason : Except Failure Another), middle)
       | .ok value => StateT.run (ExceptT.run (continuation value)) middle) := by
  change StateT.bind operation (ExceptT.bindCont continuation) before = _
  simp only [StateT.run, ExceptT.run]
  unfold StateT.bind
  cases actual : operation before with
  | mk result middle => cases result <;> rfl

private theorem plan_pure (value : Value) : PlanOnly (pure value : Action Value) := by
  intro before
  exact prospective_refl before

private theorem plan_get : PlanOnly (get : Action State) := by
  intro before
  exact prospective_refl before

private theorem plan_lift (value : Except Failure Value) : PlanOnly (liftExcept value : Action Value) := by
  intro before
  cases value <;> exact prospective_refl before

private theorem plan_throw (reason : Failure) : PlanOnly (throw reason : Action Value) := by
  intro before
  exact prospective_refl before

private theorem plan_emit (observation : ProspectiveObservation) :
    PlanOnly (emit (.planned observation)) := by
  intro before
  exact ⟨rfl, rfl,
    [⟨before.frames.length, before.commandIndex, before.snapshot, .planned observation⟩],
    rfl, by
      intro frame present
      have same := List.mem_singleton.mp present
      subst frame
      exact ⟨observation, rfl⟩⟩

private theorem plan_bind (operation : Action Value) (continuation : Value → Action Another)
    (first : PlanOnly operation) (second : ∀ value, PlanOnly (continuation value)) :
    PlanOnly (operation >>= continuation) := by
  intro before
  have firstResult := first before
  rw [run_bind]
  cases actual : StateT.run (ExceptT.run operation) before with
  | mk result middle =>
      rw [actual] at firstResult
      cases result with
      | error reason => exact firstResult
      | ok value => exact prospective_trans firstResult (second value middle)

private theorem plan_forM (entries : List Item) (operation : Item → Action PUnit)
    (each : ∀ item, PlanOnly (operation item)) : PlanOnly (entries.forM operation) := by
  induction entries with
  | nil => exact plan_pure PUnit.unit
  | cons head tail ih =>
      exact plan_bind (operation head) (fun _ => tail.forM operation) (each head) (fun _ => ih)



private theorem plan_if (condition : Bool) (operation : Action Unit)
    (onlyPlans : PlanOnly operation) : PlanOnly (if condition then operation else pure ()) := by
  cases condition with
  | false => exact plan_pure PUnit.unit
  | true => exact onlyPlans

private theorem plan_file_grant (input : Creation) (prepared : CreationContext)
    (observer : Nat) (principalClass : PrincipalClass) (action : ModeAction) :
    PlanOnly (plannedFileGrant input prepared observer principalClass action) := by
  unfold plannedFileGrant
  split
  · refine plan_bind _ _ plan_get (fun state => ?_)
    refine plan_bind _ _ (plan_lift _) (fun intended => ?_)
    refine plan_bind _ _ (plan_emit _) (fun _ => ?_)
    split
    · exact plan_throw _
    · exact plan_pure _
  · exact plan_pure _

private theorem plan_exposure (input : Creation) (prepared : CreationContext)
    (actor : Nat) (exposure : TemporaryFileExposure ModeAction) :
    PlanOnly (plannedExposure input prepared actor exposure) := by
  unfold plannedExposure
  refine plan_bind _ _ plan_get (fun state => ?_)
  refine plan_bind _ _ (plan_lift _) (fun intended => ?_)
  refine plan_bind _ _ (plan_emit _) (fun _ => ?_)
  split
  · exact plan_throw _
  · exact plan_pure _

private theorem plan_block (actor : Nat) (probe : Probe)
    (reason : TemporaryPermissionsRuntime.Failure) : PlanOnly (retainPlannedBlock actor probe reason) := by
  unfold retainPlannedBlock
  exact plan_bind _ _ (plan_emit _) (fun _ => plan_pure _)

private theorem plan_parent_bit (actor : Nat) (directory : Resource) (probe : Probe)
    (action : ModeAction) : PlanOnly (parentBit actor directory probe action) := by
  unfold parentBit
  refine plan_bind _ _ plan_get (fun state => ?_)
  refine plan_bind _ _ (plan_lift _) (fun permission => ?_)
  split
  · exact plan_bind _ _ (plan_block _ _ _) (fun _ => plan_pure _)
  · exact plan_throw _
  · exact plan_pure _

private theorem plan_subject (input : Creation) (prepared : CreationContext) (actor : Nat) :
    PlanOnly (planSubject input prepared actor) := by
  unfold planSubject
  refine plan_bind _ _ plan_get (fun state => ?_)
  split
  · exact plan_bind _ _ (plan_block _ _ _) (fun _ => plan_block _ _ _)
  · exact plan_throw _
  · refine plan_bind _ _ (plan_parent_bit _ _ _ _) (fun names => ?_)
    refine plan_bind _ _ (plan_if _ _ (plan_exposure _ _ _ _)) (fun _ => ?_)
    refine plan_bind _ _ (plan_parent_bit _ _ _ _) (fun search => ?_)
    split
    · refine plan_bind _ _ (plan_lift _) (fun principalClass => ?_)
      split
      · exact plan_exposure _ _ _ _
      · exact plan_pure _
    · exact plan_pure _

private theorem admission_plan_only (input : Creation) (prepared : CreationContext) :
    PlanOnly (admitCreation input prepared) := by
  unfold admitCreation
  refine plan_bind _ _ plan_get (fun state => ?_)
  refine plan_bind _ _ (plan_lift _) (fun observer => ?_)
  refine plan_bind _ _ (plan_lift _) (fun principalClass => ?_)
  refine plan_bind _ _ (plan_forM _ _ (fun action => plan_file_grant _ _ _ _ action)) (fun _ => ?_)
  exact plan_forM _ _ (fun actor => plan_subject _ _ actor)

theorem admission_preserves_all_original_execution_data_and_appends_only_prospective_records
    (input : Creation) (prepared : CreationContext) (before : State) :
    ProspectiveExtension before
      (StateT.run (ExceptT.run (admitCreation input prepared)) before).2 := by
  exact admission_plan_only input prepared before


/-- Once the actual admission action fails, no following creation continuation
runs. Its exact first error and entire latest state survive the bind. -/
theorem failed_admission_stops_every_following_creation_continuation
    (input : Creation) (prepared : CreationContext) (before after : State)
    (reason : Failure) (continuation : Unit → Action Value)
    (failed : StateT.run (ExceptT.run (admitCreation input prepared)) before =
      (.error reason, after)) :
    StateT.run (ExceptT.run (admitCreation input prepared >>= continuation)) before =
      (.error reason, after) ∧ ProspectiveExtension before after := by
  constructor
  · rw [run_bind, failed]
  · have onlyPlans :=
      admission_preserves_all_original_execution_data_and_appends_only_prospective_records
        input prepared before
    rw [failed] at onlyPlans
    exact onlyPlans


theorem prospective_record_is_not_an_actual_creation (plan : ProspectiveObservation)
    (creator group : Nat) (file directory : Resource) (mode : CreationMode) :
    Effect.planned plan ≠ .created creator group file directory mode := by
  intro impossible
  cases impossible

theorem prospective_record_is_not_an_actual_open (plan : ProspectiveObservation)
    (resource : Resource) (handle : FileInformationRuntime.Handle) (intent : OpenIntent)
    (creation : Option Nat) : Effect.planned plan ≠ .opened resource handle intent creation := by
  intro impossible
  cases impossible

theorem prospective_record_is_not_an_actual_read (plan : ProspectiveObservation)
    (origin : OperationOrigin) (observation : TemporaryPermissionsRuntime.ReadObservation) :
    Effect.planned plan ≠ .read origin observation := by
  intro impossible
  cases impossible

theorem prospective_record_is_not_an_actual_listing (plan : ProspectiveObservation)
    (origin : OperationOrigin) (observation : TemporaryPermissionsRuntime.ListingObservation) :
    Effect.planned plan ≠ .listed origin observation := by
  intro impossible
  cases impossible

theorem prospective_record_is_not_an_actual_configured_grant (plan : ProspectiveObservation)
    (decision : AcquisitionDecision) : Effect.planned plan ≠ .configured decision := by
  intro impossible
  cases impossible

theorem prospective_record_is_not_an_actual_exposure (plan : ProspectiveObservation)
    (decision : ExposureDecision) : Effect.planned plan ≠ .exposed decision := by
  intro impossible
  cases impossible

end CWE.TemporaryFileExecution
