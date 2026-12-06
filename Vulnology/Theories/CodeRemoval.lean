namespace CWE

/-- Original and actual code-removed implementations under the same input and
independent intended-observation policy. Behaviors include every relevant
effect, error and termination outcome; omission is not a preservation proof.
Removal must be tied to the named source occurrence, not an identical copy. -/
structure CodeRemoval (Input Site Observation : Type) where
  occurs : Site → Prop
  original : Input → Observation → Prop
  without : Site → Input → Observation → Prop

def CodeRemoval.preserves {Input Site Observation : Type}
    (m : CodeRemoval Input Site Observation) (site : Site) : Prop :=
  ∀ input observation, m.original input observation ↔ m.without site input observation

end CWE
