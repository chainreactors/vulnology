import Vulnology.CWE.StackReturn

namespace VulnologyTests.Proofs.StackReturn

theorem case_562_to_758 : (
open CWE in ∀ {F O P U E Q : Type} {m : FrameReturn F O P} {frame : F} {c : EntityReliance F O U E P Q} {usage : U} {env : E} {survives : Q}, ReturnOfStackVariableAddress m frame → c.inScope frame → (∀ p o, m.returns frame p → m.pointsInto p o → m.stackVariable frame o → c.uses frame o usage env p) → (∀ p o, c.uses frame o usage env p → c.relies frame o usage env p survives) → (∀ o, m.stackVariable frame o → ¬ c.guaranteed o usage env survives) → RelianceOnUnguaranteedBehavior c frame
) :=
fun bad scope consume relies expires => CWE.FrameReturn.to_unguaranteed bad scope consume relies expires

theorem case_562_without_758 : (
open CWE CWE.FrameReturn in ReturnOfStackVariableAddress (Origin.addressOfLocal true).model () ∧ ¬ RelianceOnUnguaranteedBehavior ignored ()
) :=
CWE.FrameReturn.without_reliance

theorem case_562_static_storage : (
open CWE CWE.FrameReturn in ¬ ReturnOfStackVariableAddress (Origin.addressOfLocal false).model ()
) :=
by decide

theorem case_562_forwarded_value : (
open CWE CWE.FrameReturn in ¬ ReturnOfStackVariableAddress Origin.incomingValue.model ()
) :=
by decide

theorem case_562_exit_ends_same_object : (
open CWE in ∀ {F O P T : Type} {m : FrameReturn F O P} {frame : F} {history : ResourceHistory O T} {exit : T}, ReturnOfStackVariableAddress m frame → (∀ object, m.stackVariable frame object → history.lifetimeEnded object exit) → ∃ p o, m.returns frame p ∧ m.pointsInto p o ∧ history.lifetimeEnded o exit
) :=
fun bad ends => CWE.FrameReturn.expires_at_exit bad ends

end VulnologyTests.Proofs.StackReturn
