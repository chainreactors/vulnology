import Vulnology.Mod.StorageMediumRuntime
import Vulnology.CWE.StorageMediumHandling
import Vulnology.CWE.StorageMediumInterpretation

namespace CWE.StorageMediumRuntime

theorem handling_present_iff {request focus} (actual : Admitted request focus)
    (sensitive critical : Nat → Prop) (carrier : Carrier) (location : DataLocation Resource Unit) :
    (handling actual sensitive critical).Present () carrier location ↔
      carrier = actual.storage.carrier ∧ location = .stored actual.storage.resource := by
  constructor
  · intro present
    have equality : some (actual.storage.carrier,DataLocation.stored actual.storage.resource) =
        some (carrier,location) := present.2.2.1
    have pairEquality := Option.some.inj equality
    exact ⟨(congrArg Prod.fst pairEquality).symm,(congrArg Prod.snd pairEquality).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨actual.member,actual.stored⟩,actual.stored,rfl,
      DataProtectionProtocol.carries_information actual.storage.carrier⟩

theorem storedCleartext_iff {request focus} (actual : Admitted request focus)
    (sensitive critical : Nat → Prop) (resource : Resource) :
    (handling actual sensitive critical).StoredCleartext () resource ↔
      resource = actual.storage.resource ∧ DataProtectionProtocol.cleartext actual.storage.carrier := by
  constructor
  · rintro ⟨carrier,present,clear⟩
    obtain ⟨carrierEquality,resourceEquality⟩ := (handling_present_iff actual sensitive critical carrier (.stored resource)).mp present
    cases carrierEquality
    exact ⟨DataLocation.stored.inj resourceEquality,clear.2⟩
  · rintro ⟨rfl,clear⟩
    exact ⟨actual.storage.carrier,(handling_present_iff actual sensitive critical _ _).mpr ⟨rfl,rfl⟩,
      DataProtectionProtocol.carries_information _,clear⟩

theorem password_storage_iff {request} (actual : Admitted request .password)
    (sensitive critical : Nat → Prop) :
    PlaintextPasswordStorage (passwordModel actual sensitive critical) () ↔
      (∃ settings, validatePasswords request.context actual.storage.snapshot = .ok settings ∧
        ∃ setting ∈ settings, setting.current = actual.storage.carrier.information) ∧
      DataProtectionProtocol.cleartext actual.storage.carrier := by
  constructor
  · rintro ⟨password,resource,stored⟩
    exact ⟨password,((storedCleartext_iff actual sensitive critical resource).mp stored).2⟩
  · rintro ⟨password,clear⟩
    exact ⟨password,actual.storage.resource,
      (storedCleartext_iff actual sensitive critical _).mpr ⟨rfl,clear⟩⟩

/-- Concrete authorization negation is justified only by a known decision.
This lemma cannot turn unavailable or ambiguous metadata into an unauthorised
actor. The successful access check supplies those applicable decisions. -/
theorem known_decision_not_true_iff_false (decision : Except Failure Bool)
    (known : ∃ value, decision = .ok value) :
    (¬ decision = .ok true) ↔ decision = .ok false := by
  obtain ⟨value,rfl⟩ := known
  cases value <;> simp

theorem explicit_read_denial_is_unauthorized {request} (actual : Admitted request .access)
    (critical : Nat → Prop) (actor value : Nat)
    (denied : readPolicy request.context actor value = .ok false) :
    ¬ (accessModel actual critical).disclosure.authorized actor value := by
  change ¬ readPolicy request.context actor value = .ok true
  rw [denied]
  simp

theorem explicit_write_denial_is_unauthorized {request} (actual : Admitted request .access)
    (critical : Nat → Prop) (actor : Nat) (resource : Resource)
    (denied : writePolicy request.context actor resource.key = .ok false) :
    ¬ (accessModel actual critical).authorizedWrite actor resource := by
  change ¬ writePolicy request.context actor resource.key = .ok true
  rw [denied]
  simp

theorem sealed_carrier_excludes_all_cleartext_media {request focus}
    (actual : Admitted request focus) (other : MediaRoles) (critical : Nat → Prop)
    (key value : Nat) (sealed : actual.storage.carrier = .idealSealed key value)
    (role : Role) :
    ¬ CleartextSensitiveStorageAt (mediaModel actual other critical) role () := by
  rintro ⟨_,resource,stored,_⟩
  have clear := ((storedCleartext_iff actual (classified request.context) critical resource).mp stored).2
  rw [sealed] at clear
  exact clear

theorem unauthorized_erase_establishes_insecure_storage {request}
    (actual : Admitted request .access) (critical : Nat → Prop) (actor : Nat)
    (sensitive : classified request.context actual.storage.carrier.information)
    (denied : writePolicy request.context actor actual.storage.resource.key = .ok false)
    (allowed : capability request.context actor actual.storage.resource.key .erase = .ok true)
    (possible : ∃ after, removeSite request.context actual.storage.snapshot actual.storage.site = .ok after) :
    InsecureSensitiveStorage (accessModel actual critical) () := by
  refine ⟨actual.storage.carrier,actual.storage.resource,?_,sensitive,Or.inr ?_⟩
  · exact (handling_present_iff actual (classified request.context) critical _ _).mpr ⟨rfl,rfl⟩
  · exact ⟨actor,explicit_write_denial_is_unauthorized actual critical _ _ denied,
      rfl,Or.inr ⟨allowed,possible⟩⟩

/-- Confidentiality requires the same actual storage, an explicitly denied
intended read, physical observation and successful carrier recovery. -/
theorem unauthorized_recovery_establishes_insecure_storage {request}
    (actual : Admitted request .access) (critical : Nat → Prop) (actor : Nat)
    (sensitive : classified request.context actual.storage.carrier.information)
    (denied : readPolicy request.context actor actual.storage.carrier.information = .ok false)
    (allowed : capability request.context actor actual.storage.resource.key .read = .ok true)
    (readable : physicallyReadable request.context actual.storage)
    (recovered : recoverCarrier request.context.knownKeys actor actual.storage.carrier =
      .ok (some actual.storage.carrier.information)) :
    InsecureSensitiveStorage (accessModel actual critical) () := by
  refine ⟨actual.storage.carrier,actual.storage.resource,?_,sensitive,Or.inl ?_⟩
  · exact (handling_present_iff actual (classified request.context) critical _ _).mpr ⟨rfl,rfl⟩
  · exact ⟨actor,explicit_read_denial_is_unauthorized actual critical _ _ denied,
      ⟨rfl,rfl,allowed,readable⟩,recovered⟩


theorem all_denied_capabilities_cannot_grant_access (context : Context)
    (entries : List ((Nat × Key × Access) × Bool))
    (table : context.capabilities = some entries)
    (denied : ∀ entry ∈ entries, entry.2 = false)
    (observer : Nat) (key : Key) (access : Access) :
    capability context observer key access ≠ .ok true := by
  intro successful
  cases admitted : actor context observer with
  | error reason =>
      simp only [capability,admitted] at successful
      change (Except.error reason : Except Failure Bool) = .ok true at successful
      contradiction
  | ok value =>
      have lookup : CheckedInput.lookupUnique Failure.unknownCapability Failure.ambiguousCapability
          (observer,key,access) entries = .ok true := by
        simpa [capability,admitted,table,CheckedInput.require] using successful
      have impossible : true = false := CheckedInput.lookupUnique_preserves_values denied lookup
      contradiction

/-- Compositional execution equations keep concrete verification at command
boundaries. They are standard List.forM/EStateM equations, not another runner. -/
theorem runIndexed_nil (context : Context) (machine : Machine) :
    runIndexed context [] machine = .ok () machine := rfl

theorem runIndexed_success (context : Context) (command : Command) (index : Nat)
    (rest : List (Command × Nat)) (before middle : Machine)
    (result : EStateM.Result Failure Machine Unit)
    (step : framed (.command index) (.command command) (perform context command) before = .ok () middle)
    (tail : runIndexed context rest middle = result) :
    runIndexed context ((command,index) :: rest) before = result := by
  change EStateM.seqRight (framed (.command index) (.command command) (perform context command))
    (fun _ => runIndexed context rest) before = result
  simp only [EStateM.seqRight,step,tail]

theorem runIndexed_failure (context : Context) (command : Command) (index : Nat)
    (rest : List (Command × Nat)) (before retained : Machine) (reason : Failure)
    (step : framed (.command index) (.command command) (perform context command) before = .error reason retained) :
    runIndexed context ((command,index) :: rest) before = .error reason retained := by
  change EStateM.seqRight (framed (.command index) (.command command) (perform context command))
    (fun _ => runIndexed context rest) before = .error reason retained
  simp only [EStateM.seqRight,step]

theorem evaluate_prepared_execution (request : Request) (prepared : Prepared)
    (result : EStateM.Result Failure Machine Unit)
    (preparation : prepare request = .ok prepared)
    (execution : EStateM.bind
      (initializeStorage request.context prepared.allocations)
      (fun _ : Unit => run request.context request.commands) prepared.machine = result) :
    evaluate request = finishEvaluation request prepared.allocations result := by
  unfold evaluate
  rw [preparation]
  exact congrArg (finishEvaluation request prepared.allocations) execution

theorem first_error_keeps_partial_machine (first : Action Unit) (continuation : Unit → Action Unit)
    (machine retained : Machine) (reason : Failure)
    (actual : first machine = .error reason retained) :
    EStateM.bind first continuation machine = .error reason retained := by
  simp only [EStateM.bind,actual]

theorem failure_frame_keeps_original_operation_and_partial_effects
    (position : Position) (operation : Operation) (action : Action Unit)
    (machine retained : Machine) (reason : Failure)
    (actual : action {machine with
      frames := machine.frames ++ [⟨position,operation,.started⟩]
      trace := machine.trace ++ [.started position]} = .error reason retained) :
    framed position operation action machine = .error reason {retained with
      frames := retained.frames ++ [⟨position,operation,.failed reason⟩]
      failureAt := some position} := by
  simp only [framed,actual]

theorem evaluation_retains_entire_original_request (request : Request) :
    (evaluate request).input = request := by
  unfold evaluate
  split
  · rfl
  · unfold finishEvaluation
    split <;> rfl

theorem audit_preserves_entire_redacted_history (operation : Request → Evaluation)
    (request : Request) (history : List Audit) :
    (execute operation request history).2 = history ++ [⟨request.occurrence,summarize (operation request)⟩] := rfl

end CWE.StorageMediumRuntime
