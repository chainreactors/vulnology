import Vulnology.CWE.SentinelEdit

namespace CWE.SentinelLinks

abbrev Links := List (Option Nat)

def endsAt (links : Links) (node : Nat) : Prop := links[node]? = some none

def relink (before : Links) (node : Fin before.length) (next : Option (Fin before.length)) :
    SentinelEdit Unit Links Links Nat where
  edit := {
    transformation := {
      inScope := fun _ => True
      input := fun _ => before
      output := fun _ => before.set node.val (next.map Fin.val)
      performed := fun _ old new => new = old.set node.val (next.map Fin.val)
      required := fun _ new => ∀ k, endsAt before k ↔ endsAt new k }
    sourceMeaning := fun _ => endsAt
    targetMeaning := fun _ => endsAt }
  keep := fun _ _ => True
  forbidNew := fun _ _ => True

theorem extending_terminal_node :
    DeletionOfDataStructureSentinel (relink [none, none] ⟨0, by decide⟩ (some ⟨1, by decide⟩)) () :=
  ⟨trivial, rfl, 0, trivial, rfl, by simp [relink, endsAt]⟩

theorem cutting_successor :
    AdditionOfDataStructureSentinel (relink [some 1, none] ⟨0, by decide⟩ none) () :=
  ⟨trivial, rfl, 0, trivial, by simp [relink, endsAt], rfl⟩

end CWE.SentinelLinks
