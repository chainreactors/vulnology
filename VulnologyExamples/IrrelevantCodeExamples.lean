import Vulnology.CWE.IrrelevantCodeSource

namespace CWE.IrrelevantCode.Examples

open Source

def before : Inventory :=
  ⟨"witness-statement-removal-source/1", "example", "example", "f", 1, 12,
    [⟨2, [], []⟩, ⟨4, [], [⟨4, 2⟩]⟩, ⟨8, [⟨8, 2⟩], []⟩],
    [⟨0, 4⟩, ⟨4, 1⟩, ⟨6, 10⟩, ⟨10, 1⟩], [0, 1, 4], [⟨4, 7⟩]⟩

def span : SourceEdit.Span := ⟨4, 7⟩

def after : Inventory :=
  { before with
    statements := [⟨2, [], []⟩, ⟨8, [⟨8, 2⟩], []⟩]
    edges := [⟨0, 4⟩, ⟨4, 1⟩, ⟨10, 1⟩]
    removable_spans := [] }

def live : Inventory := { before with edges := [⟨0, 4⟩, ⟨4, 6⟩, ⟨6, 10⟩, ⟨10, 1⟩] }
def denial : Inventory := { after with edges := [] }
def extraBranch : Inventory := { after with edges := after.edges ++ [⟨4, 10⟩] }
def changedBinding : Inventory := { after with statements := [⟨2, [], []⟩, ⟨8, [⟨8, 3⟩], []⟩] }

theorem all_effects_preserved {Value Event : Type}
    (effects : (Nat × Value) → Event → (Nat × Value) → Prop) :
    CWE.IrrelevantCode (before.removal after span.start_byte effects) span.start_byte := by
  exact Inventory.removal_preserves (by decide) effects

-- A finite command language with explicit no-op and emitted event commands.
-- The observer is the complete emission sequence, including audit events.
def commands (program : List (Option Nat)) : CodeRemoval Unit Nat (List Nat) where
  occurs site := site < program.length
  original _ trace := trace = program.filterMap id
  without site _ trace := trace = ((program.take site) ++ program.drop (site + 1)).filterMap id

theorem no_op_is_irrelevant : CWE.IrrelevantCode (commands [none, some 7]) 0 := by
  refine ⟨by change 0 < 2; decide, ?_⟩
  intro input trace
  rfl

theorem audit_is_relevant : ¬ CWE.IrrelevantCode (commands [some 7]) 0 := by
  intro irrelevant
  have lost := (irrelevant.2 () [7]).mp rfl
  contradiction

-- Empty finite prefixes alone cannot distinguish a stopped machine from one
-- that is about to diverge. Neither stopping nor divergence may be dropped.
def spinning (_ : Unit) (_ : Unit) (_ : Unit) : Prop := True
def halted (_ : Unit) (_ : Unit) (_ : Unit) : Prop := False

theorem divergence_is_observable :
    TransitionSystem.Produces spinning () (.infinite (fun _ => ()) (fun _ => ())) ∧
    ¬ TransitionSystem.Produces halted () (.infinite (fun _ => ()) (fun _ => ())) := by
  refine ⟨⟨rfl, fun _ => trivial⟩, ?_⟩
  intro run
  exact run.2 0

theorem stopping_is_observable :
    TransitionSystem.Produces halted () (.stopped [] ()) ∧
    ¬ TransitionSystem.Produces spinning () (.stopped [] ()) := by
  refine ⟨⟨.nil (), by rintro ⟨_, _, impossible⟩; exact impossible⟩, ?_⟩
  intro run
  exact run.2 ⟨(), (), trivial⟩

end CWE.IrrelevantCode.Examples
