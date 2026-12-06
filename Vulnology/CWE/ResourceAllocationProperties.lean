import Vulnology.CWE.ResourceAllocationRuntime
import Vulnology.CWE.ResourceAllocationInterpretation

namespace CWE.ResourceAllocationRuntime

theorem sound_matches_supported_contract (restriction : Restriction) (amounts : List Nat) (bound : Nat) :
    restriction.sound amounts bound = true ↔
      ∀ amount ∈ amounts, restriction.permits amount = true → amount ≤ bound := by
  simp only [Restriction.sound,List.all_eq_true]
  constructor
  · intro all amount present accepted
    have admitted := all amount present
    simpa [accepted] using admitted
  · intro all amount present
    cases accepted : restriction.permits amount with
    | false => simp
    | true => simpa using all amount present accepted

theorem checked_is_effective_on_supported_domain (amounts : List Nat) (bound : Nat) :
    (Restriction.checked bound).applied = true ∧
    (Restriction.checked bound).sound amounts bound = true := by
  refine ⟨rfl, (sound_matches_supported_contract _ _ _).2 ?_⟩
  intro amount _ actual
  simpa [Restriction.permits] using actual

theorem unrestricted_requires_no_bound (program : Program) (capacity : Nat)
    (actor : Nat) (dimension : Dimension) (bound : Nat) :
    ¬ (model program (some [(actor,.unrestricted)]) capacity).required () actor () dimension bound := by
  rintro ⟨size,count,required,_⟩
  have actual : approval (some [(actor,.unrestricted)]) actor = .ok .unrestricted := by
    change CheckedInput.lookupUnique Failure.unknownActor Failure.ambiguousActor actor
      [(actor,Approval.unrestricted)] = .ok Approval.unrestricted
    simp [CheckedInput.lookupUnique]
  rw [actual] at required
  cases required

theorem unknown_approval_is_not_unrestricted (actor : Nat) :
    approval none actor = .error .missingApprovals := rfl

theorem complete_history (operation : Request → Evaluation) (request : Request) (history : List Audit) :
    execute operation request history =
      (operation request,history ++ [⟨request.occurrence,operation request⟩]) := rfl

theorem complete_peak_history (operation : PeakRequest → Except Failure Bool)
    (request : PeakRequest) (history : List PeakAudit) :
    executeCapacity operation request history =
      (operation request,history ++ [⟨request.occurrence,operation request⟩]) := rfl

/-- Once the first command fails, no later command runs and no earlier state
or successful event is erased. This applies to every partial state. -/
theorem drive_stops_at_first_failure (program approvals capacity state command rest reason)
    (failed : (dispatch program approvals capacity state command).2 = some reason) :
    drive program approvals capacity state (command :: rest) =
      ((dispatch program approvals capacity state command).1,some reason) := by
  simp [drive,failed]

theorem dispatch_allocation_uses_actual_checks (program approvals capacity before command allocation)
    (actual : (dispatch program approvals capacity before command).1.events =
      before.events ++ [.allocated allocation]) :
    allocation.sizeRestriction = program.size ∧ allocation.countRestriction = program.count ∧
    approval approvals allocation.actor = .ok allocation.approval := by
  cases command <;> simp only [dispatch] at actual
  all_goals repeat' (first | split at actual)
  all_goals simp only [fail,record,Prod.fst] at actual
  all_goals first
    | solve
      | have event := (List.cons.inj (List.append_cancel_left actual)).1
        cases event
    | solve
      | have event := (List.cons.inj (List.append_cancel_left actual)).1
        have same := Event.allocated.inj event
        cases same
        exact ⟨rfl,rfl,by assumption⟩
    | solve
      | have length := congrArg List.length actual
        simp at length

theorem count_domain_exact (capacity amount : Nat) :
    amount ∈ supportedAmounts .count capacity ↔ 0 < amount ∧ amount ≤ capacity := by
  simp only [supportedAmounts,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨n,less,rfl⟩
    omega
  · rintro ⟨positive,bounded⟩
    exact ⟨amount-1,by omega,by omega⟩

theorem reference_required_bound {actor dimension bound}
    (required : (model checkedProgram referenceApprovals 6).required () actor () dimension bound) :
    bound = 2 := by
  obtain ⟨size,count,actual,selected⟩ := required
  change CheckedInput.lookupUnique Failure.unknownActor Failure.ambiguousActor actor
    [(1,Approval.bounded 2 2)] = .ok (Approval.bounded size count) at actual
  have same : Approval.bounded size count = Approval.bounded 2 2 :=
    CheckedInput.lookupUnique_preserves_values (fun entry present => by
      have exactEntry : entry = (1,Approval.bounded 2 2) := by simpa using present
      cases exactEntry
      rfl) actual
  cases same
  cases dimension <;> exact selected

theorem checked_actual_allocation_is_effective {before command after actor dimension bound}
    (step : (model checkedProgram referenceApprovals 6).control.protocol.step before command after)
    (allocation : (model checkedProgram referenceApprovals 6).control.allocation before command after ())
    (required : (model checkedProgram referenceApprovals 6).required () actor () dimension bound) :
    EffectiveAppliedRestriction (model checkedProgram referenceApprovals 6)
      before command after () actor () dimension bound := by
  obtain ⟨record,events⟩ := allocation
  have fields := dispatch_allocation_uses_actual_checks checkedProgram referenceApprovals (some 6)
    before command record (by rw [← step.2]; exact events)
  have last : lastAllocation after = some record := by simp [lastAllocation,events]
  have boundTwo := reference_required_bound required
  subst bound
  constructor
  · refine ⟨record,last,?_⟩
    cases dimension <;> simp [Allocation.restriction,fields.1,fields.2.1,checkedProgram,Restriction.applied]
  · intro amount _ permitted
    obtain ⟨found,foundLast,admitted⟩ := permitted
    have same : record = found := Option.some.inj (last.symm.trans foundLast)
    subst found
    cases dimension <;>
      simpa [Allocation.restriction,fields.1,fields.2.1,checkedProgram,Restriction.permits] using admitted

theorem checked_model_excludes_770 :
    ¬ AllocationWithoutIntendedLimits (model checkedProgram referenceApprovals 6) := by
  rintro ⟨history,before,command,after,resource,actor,site,dimension,bound,
    _,step,allocation,_,_,_,_,required,ineffective⟩
  cases resource
  cases site
  exact ineffective (checked_actual_allocation_is_effective step allocation required)

theorem controlled_allocation_is_effective {program approvals capacity before command after
    actor dimension bound}
    (step : (model program approvals capacity).control.protocol.step before command after)
    (onBehalf : (model program approvals capacity).allocatesFor before command after () actor ())
    (required : (model program approvals capacity).required () actor () dimension bound)
    (controlled : allocationsControlled capacity after = true) :
    EffectiveAppliedRestriction (model program approvals capacity)
      before command after () actor () dimension bound := by
  obtain ⟨record,events,actorSame⟩ := onBehalf
  have fields := dispatch_allocation_uses_actual_checks program approvals (some capacity)
    before command record (by rw [← step.2]; exact events)
  obtain ⟨size,count,intended,boundSame⟩ := required
  have actualApproval := fields.2.2
  rw [actorSame] at actualApproval
  have approved : record.approval = .bounded size count :=
    Except.ok.inj (actualApproval.symm.trans intended)
  have present : Event.allocated record ∈ after.events := by simp [events]
  have contract : allocationControlled capacity record = true :=
    List.all_eq_true.mp controlled (.allocated record) present
  simp only [allocationControlled,approved,Bool.and_eq_true] at contract
  have last : lastAllocation after = some record := by simp [lastAllocation,events]
  cases dimension <;> subst bound
  · refine ⟨⟨record,last,contract.1.1.1⟩,?_⟩
    intro amount supported permitted
    obtain ⟨found,foundLast,admitted⟩ := permitted
    have same : record = found := Option.some.inj (last.symm.trans foundLast)
    subst found
    exact (sound_matches_supported_contract _ _ _).1 contract.1.1.2 amount supported admitted
  · refine ⟨⟨record,last,contract.1.2⟩,?_⟩
    intro amount supported permitted
    obtain ⟨found,foundLast,admitted⟩ := permitted
    have same : record = found := Option.some.inj (last.symm.trans foundLast)
    subst found
    exact (sound_matches_supported_contract _ _ _).1 contract.2 amount supported admitted

theorem runtime_770_implies_400 (program approvals capacity)
    (weakness : AllocationWithoutIntendedLimits (model program approvals capacity)) :
    ImproperLimitedResourceControl (control program approvals capacity) := by
  apply allocationWithoutLimits_implies_400 (m := model program approvals capacity) ?_ weakness
  intro before command after resource actor site dimension bound step _ onBehalf required ineffective controlled
  cases resource
  cases site
  exact ineffective (controlled_allocation_is_effective step onBehalf required controlled.2)

theorem dispatch_retains_every_error (program approvals capacity before command) :
    (dispatch program approvals capacity before command).1.errors =
      before.errors ++ (dispatch program approvals capacity before command).2.toList := by
  cases command <;> simp only [dispatch]
  all_goals repeat' (first | split)
  all_goals simp [fail,record]

theorem drive_has_real_first_failure_run (program approvals capacity commands state)
    (clean : state.errors = []) :
    ∃ events, TransitionSystem.Runs (control program approvals capacity).protocol.step
      state events (drive program approvals (some capacity) state commands).1 := by
  induction commands generalizing state with
  | nil => exact ⟨[],.nil _⟩
  | cons command rest ih =>
      cases result : (dispatch program approvals (some capacity) state command).2 with
      | some reason =>
          refine ⟨[command],?_⟩
          simpa only [drive,result] using
            (TransitionSystem.Runs.cons
              (show (control program approvals capacity).protocol.step state command
                (dispatch program approvals (some capacity) state command).1 from ⟨clean,rfl⟩)
              (.nil _))
      | none =>
          have nextClean : (dispatch program approvals (some capacity) state command).1.errors = [] := by
            rw [dispatch_retains_every_error,result,clean]
            rfl
          obtain ⟨events,actual⟩ := ih _ nextClean
          refine ⟨command :: events,?_⟩
          simpa only [drive,result] using
            (TransitionSystem.Runs.cons
              (show (control program approvals capacity).protocol.step state command
                (dispatch program approvals (some capacity) state command).1 from ⟨clean,rfl⟩) actual)

theorem no_protocol_action_after_first_error (program approvals capacity before command after)
    (errorPresent : before.errors ≠ []) :
    ¬ (control program approvals capacity).protocol.step before command after :=
  fun step => errorPresent step.1

theorem interpreted_workload_410 (request : WorkloadRequest) (observation : WorkloadObservation)
    (actual : observeWorkload request = .ok observation)
    (shortage : observation.capacity < observation.peakDemand) :
    InsufficientResourcePool (workloadModel request observation) :=
  ⟨(),(),trivial,actual,actual,actual,shortage⟩

theorem workload_complete_history (operation : WorkloadRequest → Except Failure WorkloadObservation)
    (request : WorkloadRequest) (history : List WorkloadAudit) :
    executeWorkload operation request history =
      (operation request,history ++ [⟨request.allocation.occurrence,operation request⟩]) := rfl

end CWE.ResourceAllocationRuntime
