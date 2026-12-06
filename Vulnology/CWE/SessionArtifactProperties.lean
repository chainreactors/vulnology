import Vulnology.CWE.SessionArtifactRuntime

namespace CWE.SessionArtifactRuntime

variable {Artifact : Type} [DecidableEq Artifact]

omit [DecidableEq Artifact] in
theorem create_source {request : Creation Artifact} {artifact issued}
    (accepted : create request artifact = .ok issued) :
    issued = ⟨request, artifact, SessionProtocol.establish SessionProtocol.initial request.login⟩ := by
  unfold create at accepted
  dsimp only at accepted
  split at accepted
  · split at accepted
    · cases accepted; rfl
    · cases accepted
  · cases accepted
  · cases accepted

/-- One successful step exposes all of its checked inputs. Reuse this
decomposition rather than separately reasoning through error branches in
every proof about the complete issuance list. -/
theorem issue_cons {selection : Selection Artifact} {seenSessions seenArtifacts request rest outputs}
    (accepted : issue selection seenSessions seenArtifacts (request :: rest) = .ok outputs) :
    ∃ artifact head tail,
      request.key ∉ seenSessions ∧ selected selection request = .ok artifact ∧
      (selection = .perSession → artifact ∉ seenArtifacts) ∧
      create request artifact = .ok head ∧
      issue selection (request.key :: seenSessions) (artifact :: seenArtifacts) rest = .ok tail ∧
      outputs = head :: tail := by
  simp only [issue, bind, Except.bind, pure, Except.pure] at accepted
  split at accepted
  · cases accepted
  · rename_i freshKey
    cases chosen : selected selection request with
    | error failure => simp [chosen] at accepted
    | ok artifact =>
      simp only [chosen] at accepted
      split at accepted
      · cases accepted
      · rename_i freshArtifact
        cases created : create request artifact with
        | error failure => simp [created] at accepted
        | ok head =>
          simp only [created] at accepted
          cases remaining : issue selection (request.key :: seenSessions) (artifact :: seenArtifacts) rest with
          | error failure => simp [remaining] at accepted
          | ok tail =>
            have same : outputs = head :: tail := by simpa [remaining] using accepted.symm
            exact ⟨artifact, head, tail, freshKey, rfl,
              fun perSession used => freshArtifact ⟨perSession, used⟩, created, remaining, same⟩

theorem issue_avoids_prior_artifacts {seenSessions seenArtifacts requests outputs}
    (accepted : issue (Selection.perSession (Artifact := Artifact)) seenSessions seenArtifacts requests = .ok outputs) :
    ∀ issued ∈ outputs, issued.artifact ∉ seenArtifacts := by
  induction requests generalizing seenSessions seenArtifacts outputs with
  | nil => cases accepted; simp
  | cons request rest ih =>
    rcases issue_cons accepted with ⟨artifact, head, tail, _, _, fresh, created, remaining, rfl⟩
    have source := create_source created
    intro issued present
    rcases List.mem_cons.mp present with rfl | later
    · rw [source]; exact fresh rfl
    · exact fun used => ih remaining issued later (List.mem_cons_of_mem artifact used)

theorem issue_unique_bindings {seenSessions seenArtifacts requests outputs}
    (accepted : issue (Selection.perSession (Artifact := Artifact)) seenSessions seenArtifacts requests = .ok outputs) :
    ∀ first ∈ outputs, ∀ second ∈ outputs,
      first.artifact = second.artifact → first.creation.key = second.creation.key := by
  induction requests generalizing seenSessions seenArtifacts outputs with
  | nil => cases accepted; simp
  | cons request rest ih =>
    rcases issue_cons accepted with ⟨artifact, head, tail, _, _, _, created, remaining, rfl⟩
    have source := create_source created
    have tailFresh := issue_avoids_prior_artifacts remaining
    intro first firstIn second secondIn same
    rcases List.mem_cons.mp firstIn with rfl | firstLater
    · rcases List.mem_cons.mp secondIn with rfl | secondLater
      · rfl
      · have selected : second.artifact = artifact := same.symm.trans (congrArg Issued.artifact source)
        exact False.elim (tailFresh second secondLater (by simp [selected]))
    · rcases List.mem_cons.mp secondIn with rfl | secondLater
      · have selected : first.artifact = artifact := same.trans (congrArg Issued.artifact source)
        exact False.elim (tailFresh first firstLater (by simp [selected]))
      · exact ih remaining first firstLater second secondLater same

theorem issue_shared_binding {artifact : Artifact} {seenSessions seenArtifacts requests outputs}
    (accepted : issue (.shared (some artifact)) seenSessions seenArtifacts requests = .ok outputs) :
    ∀ issued ∈ outputs, issued.artifact = artifact := by
  induction requests generalizing seenSessions seenArtifacts outputs with
  | nil => cases accepted; simp
  | cons request rest ih =>
    rcases issue_cons accepted with ⟨chosen, head, tail, _, selected, _, created, remaining, rfl⟩
    have same : artifact = chosen := by simpa [SessionArtifactRuntime.selected, CheckedInput.require] using selected
    subst chosen
    intro issued present
    rcases List.mem_cons.mp present with rfl | later
    · exact congrArg Issued.artifact (create_source created)
    · exact ih remaining issued later

theorem completed_issuance {selection : Selection Artifact} {inventory outputs}
    (completed : evaluate selection inventory = .completed outputs) :
    ∃ requests, inventory = some requests ∧ issue selection [] [] requests = .ok outputs := by
  cases inventory with
  | none => simp [evaluate, CheckedInput.require, bind, Except.bind] at completed
  | some requests =>
    cases issued : issue selection [] [] requests with
    | error failure => simp [evaluate, CheckedInput.require, bind, Except.bind, issued] at completed
    | ok actual =>
      have same : actual = outputs := by
        simpa [evaluate, CheckedInput.require, bind, Except.bind, issued] using completed
      subst actual
      exact ⟨requests, rfl, issued⟩

theorem full_result_preserves_history (selection occurrence inventory history) :
    (execute (Artifact := Artifact) selection occurrence inventory history).2 =
      history ++ [⟨occurrence, summarize (evaluate selection inventory)⟩] := rfl

theorem access_preserves_history (occurrence issued presented moment history) :
    (access (Artifact := Artifact) occurrence issued presented moment history).2 =
      history ++ [⟨occurrence, (operate issued presented moment).verdict⟩] := rfl

end CWE.SessionArtifactRuntime
