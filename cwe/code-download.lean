namespace CWE

inductive DownloadKind where
  | source | executable | data
  deriving DecidableEq

/-- One use of a fetched revision. Both assurance judgments apply before execution
of the returned artifact and use the required strength for this deployment. -/
structure CodeDownload (Location Artifact : Type) where
  remote : Location → Prop
  fetched : Location → Artifact → Prop
  kind : Artifact → DownloadKind
  executesResponse : Location → Artifact → Prop
  originVerified : Location → Artifact → Prop
  integrityVerified : Location → Artifact → Prop

def DownloadOfCodeWithoutIntegrityCheck {L A : Type} (d : CodeDownload L A) (l : L) (a : A) : Prop :=
  d.remote l ∧ d.fetched l a ∧ d.kind a ≠ .data ∧ d.executesResponse l a ∧
    ¬ (d.originVerified l a ∧ d.integrityVerified l a)

theorem CodeDownload.checked_before_use {L A : Type} {d : CodeDownload L A} {l a}
    (origin : d.originVerified l a) (bytes : d.integrityVerified l a) :
    ¬ DownloadOfCodeWithoutIntegrityCheck d l a := fun bad => bad.2.2.2.2 ⟨origin,bytes⟩

theorem CodeDownload.not_executed {L A : Type} {d : CodeDownload L A} {l a} (stopped : ¬ d.executesResponse l a) :
    ¬ DownloadOfCodeWithoutIntegrityCheck d l a := fun bad => stopped bad.2.2.2.1

end CWE
