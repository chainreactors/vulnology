import Vulnology.Mod.ResourceLifetime

namespace CWE.OwnedPages

open ResourceTrace

inductive Action where | allocate | alias | write | seek | read | closeCall | released
  deriving DecidableEq

def actions (read : Bool) : List Action :=
  [.allocate, .alias, .write] ++ (if read then [.seek, .read] else []) ++ [.closeCall, .released]

/-- The return of close ends the mapping. Entering close records only a free call.
Binding an alias and using the alias both reference the same allocation generation. -/
def Action.record (generation base : Nat) : Action → Record
  | .allocate => .allocate generation base
  | .alias | .seek => .reference generation base
  | .write | .read => .dereference generation base
  | .closeCall => .free generation base false true
  | .released => .deallocate generation

def schedule (first second : Bool) (base₀ base₁ : Nat) : List Record :=
  (actions first).map (Action.record 0 base₀) ++ (actions second).map (Action.record 1 base₁)

/-- All execution prefixes, conditional skips and early cleanup paths lie in this
conservative set of ordered subtraces. Equality of the two bases is unrestricted. -/
def Admitted (log : List Record) := ∃ first second base₀ base₁, log.Sublist (schedule first second base₀ base₁)

private def ordered (earlier later : Record) : Bool :=
  match later with
  | .free g _ _ _ => match earlier with | .free h _ _ _ => h != g | _ => true
  | .reference g _ | .dereference g _ => !(earlier.releases g)
  | _ => true

private theorem ordered_schedule (first second : Bool) (base₀ base₁ : Nat) :
    (schedule first second base₀ base₁).Pairwise (fun a b => ordered a b = true) := by
  cases first <;> cases second <;> exact of_decide_eq_true rfl

private theorem ordered_at {log : List Record} (ok : Admitted log) {first second : Fin log.length}
    (prior : first.val < second.val) : ordered (recordAt log first) (recordAt log second) = true := by
  obtain ⟨a,b,x,y,sub⟩ := ok
  exact (List.pairwise_iff_getElem.mp ((ordered_schedule a b x y).sublist sub)) _ _ first.isLt second.isLt prior

theorem no_double_free {log : List Record} (run : Admitted log) (allocation : Nat) (when : Fin log.length) :
    ¬ DoubleFree (ResourceExamples.memory log) allocation when := by
  rintro ⟨_, _, first, _, _, _, _, ⟨c₁,k₁,call₁⟩, prior, ⟨c₂,k₂,call₂⟩⟩
  have h := ordered_at run prior
  simp [call₁, call₂, ordered] at h

theorem no_use_after_free {log : List Record} (run : Admitted log) (allocation : Nat) (when : Fin log.length) :
    ¬ UseAfterFree (ResourceExamples.memory log) allocation when := by
  rintro ⟨_, _, freed, _, _, _, _, completed, prior, used⟩
  have h := ordered_at run prior
  change (recordAt log freed).releases allocation = true at completed
  obtain ref | deref := used
  · simp [ref, ordered, completed] at h
  · simp [deref, ordered, completed] at h

end CWE.OwnedPages
