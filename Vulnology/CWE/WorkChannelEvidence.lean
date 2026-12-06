import Vulnology.Theories.Material
import Vulnology.CWE.FunctionChannels

namespace CWE.WorkChannel

inductive Purpose where | administration | restricted | ordinary
  deriving DecidableEq, Lean.FromJson

structure Main where
  purpose : Purpose
  guarantees : List String
  obligations : List String

inductive Comparison where | ordered | retainEach
  deriving DecidableEq, Lean.FromJson

def Comparison.requirement : Comparison → ChannelLevel String
  | .ordered => .ordered String
  | .retainEach => .retainEach String

structure Pair where
  same : Bool
  main : List String
  other : List String
  scale : List String
  mode : Comparison

private def defense {Ch : Type} (observed : Ch → List String) (required : List String) :
    Protection (Ch × Unit) String String where
  required _ t := t ∈ required
  definedFor c t := c = t
  applied c path := c ∈ observed path.1
  sufficient _ _ _ := True

private theorem covered {Ch : Type} (held : Ch → List String) (must : List String) (c : Ch) (t : String) :
    (defense held must).Covered (c,()) t ↔ t ∈ held c := by simp [Protection.Covered, defense]

/-- A singleton projection suffices for a primary duty. The alternate-channel
contract, comparisons and availability are outside this projection. -/
def Main.model (e : Main) : FunctionChannels Unit Unit String String :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ => e.purpose = .administration, fun _ => e.purpose = .restricted,
    defense (fun _ => e.guarantees) e.obligations, fun _ _ => False, fun _ => .retainEach String⟩

abbrev Main.meaning (e : Main) := UnprotectedPrimaryChannel e.model () ()

def Main.test (e : Main) := e.purpose != .ordinary && e.obligations.any (fun t => !e.guarantees.contains t)

theorem Main.correct (e : Main) : e.test = true ↔ e.meaning := by
  cases h : e.purpose <;> simp [test, meaning, UnprotectedPrimaryChannel, model, ProtectionMechanismFailure,
    Protection.Covered, defense, h, List.any_eq_true]

/-- The protected primary can itself omit a separate requirement. Relative
comparison uses effective guarantees in the reviewed scale for this operation. -/
def Pair.model (e : Pair) : FunctionChannels Bool Unit String String :=
  ⟨fun c _ => c = false, fun c _ => c = true ∧ e.same = true, fun _ => False, fun _ => False,
    defense (fun c => if c then e.other else e.main) [], fun _ t => t ∈ e.scale, fun _ => e.mode.requirement⟩

abbrev Pair.meaning (e : Pair) := UnprotectedAlternateChannel e.model false true ()

def included (held baseline scale : List String) : Bool :=
  scale.all fun t => !held.contains t || baseline.contains t

private theorem included_iff (a b scale : List String) :
    included a b scale = true ↔ ∀ t ∈ scale, t ∈ a → t ∈ b := by
  simp [included, List.all_eq_true, Bool.or_eq_true, Classical.or_iff_not_imp_left]

def Comparison.assessed : Comparison → Bool → Bool → Bool
  | .ordered, enough, comparable => enough || comparable
  | .retainEach, _, _ => true

def Pair.assessed (e : Pair) :=
  e.mode.assessed (included e.main e.other e.scale) (included e.other e.main e.scale)

def Pair.test (e : Pair) := e.same && !e.main.isEmpty && e.assessed && !included e.main e.other e.scale

theorem Pair.correct (e : Pair) : e.test = true ↔ e.meaning := by
  have nonempty : e.main.isEmpty = false ↔ ∃ t, t ∈ e.main := by cases e.main <;> simp
  cases mode : e.mode <;> simp +contextual [test, assessed, meaning, UnprotectedAlternateChannel,
    FunctionChannels.Assessed, FunctionChannels.Meets, FunctionChannels.Protected, FunctionChannels.guarantees,
    Pair.model, mode, Comparison.requirement, Comparison.assessed, ChannelLevel.ordered,
    ChannelLevel.retainEach, ChannelLevel.retains, covered, ← Bool.not_eq_true, included_iff, nonempty, and_assoc]

end CWE.WorkChannel
