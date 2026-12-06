import Vulnology.CWE.WebRedirect
import Vulnology.CWE.CWE705ControlFlowScoping
import Vulnology.CWE.ControlFlowImplementation
import Vulnology.CWE.CWE664ResourceControl
import Vulnology.CWE.RedirectRelations

namespace CWE.WebRedirect.Examples

/-- Finite uninterpreted choices exercise the definition without issuing HTTP requests. -/
def link (user uses allowed external : Bool) : Destination Unit Unit Unit :=
  ⟨⟨⟨fun _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ => allowed = true,
    fun _ _ _ => uses = true⟩, fun _ _ => user = true⟩, fun _ => True, fun _ _ => external = true⟩

theorem link_iff (u v a x : Bool) :
    URLRedirectionToUntrustedSite (link u v a x) () ↔ u = true ∧ v = true ∧ a = false ∧ x = true := by
  cases u <;> cases v <;> cases a <;> cases x <;>
    simp [URLRedirectionToUntrustedSite, link, ControlledReference.crosses]

abbrev crossing := link true true false true
abbrev nonweb := link true true false false

theorem transmitted : URLRedirectionToUntrustedSite crossing () :=
  (link_iff _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩

theorem other_resource : ExternallyControlledReferenceToAnotherSphere nonweb.links () ∧
    ¬ URLRedirectionToUntrustedSite nonweb () :=
  ⟨⟨(),(),trivial,trivial,rfl,trivial,rfl,by change false ≠ true; decide⟩, by simp [nonweb, link_iff]⟩

def continued : HandlerRun Unit Unit := ⟨some (), some ()⟩
def stopped : HandlerRun Unit Unit := ⟨some (), none⟩

theorem continued_after_send : ExecutionAfterRedirect continued := ⟨rfl,rfl⟩

def resume (permitsWork : Bool) : ControlResume.Observation Unit Unit Unit :=
  ⟨(),.completed,continued.firstAfterSend, fun next => next = none ∨ permitsWork = true⟩

theorem wrong_resume : IncorrectControlFlowScoping (resume false).model () :=
  scope_after_send continued _ (by intro s; simp) continued_after_send

theorem permitted_resume : ExecutionAfterRedirect continued ∧ ¬ IncorrectControlFlowScoping (resume true).model () :=
  ⟨continued_after_send, fun wrong => (ControlResume.Observation.incorrect_iff _).mp wrong (Or.inr rfl)⟩

def program (alwaysContinues : Bool) : ControlFlowImplementation Bool (HandlerRun Unit Unit) Unit where
  calculation := ⟨fun _ => True, fun i b => b = if alwaysContinues || i then continued else stopped,
    fun _ b => ¬ ExecutionAfterRedirect b, fun _ _ _ => False⟩
  follows _ _ _ := True

theorem always_continues : AlwaysIncorrectControlFlowImplementation (program true) := by
  apply incorrect_path (program true) true continued () trivial rfl trivial continued_after_send
  · intro i b _ produced _ _
    change b = (if true || i then continued else stopped) at produced
    simp at produced
    exact produced ▸ continued_after_send
  · intro i b bad valid
    exact valid bad

theorem mixed_path : ExecutionAfterRedirect continued ∧ ¬ AlwaysIncorrectControlFlowImplementation (program false) := by
  refine ⟨continued_after_send, ?_⟩
  rintro ⟨path, _, wrong⟩
  exact wrong false stopped trivial rfl trivial (terminal (some ()))

def lifecycle (controlled : Bool) : ResourceProtocol Unit Unit Unit :=
  ⟨fun _ _ _ => True, fun _ _ => True, fun _ _ => controlled = true⟩

theorem loses_control : ImproperResourceControl (lifecycle false) () := by
  apply ControlledReference.uncontrolled_resource crossing.links () _ () _ (to_other_sphere transmitted)
  intro n r _
  exact ⟨[()], (), .cons trivial (.nil ()), trivial, fun impossible => by cases impossible⟩

theorem maintained : ExternallyControlledReferenceToAnotherSphere crossing.links () ∧
    ¬ ImproperResourceControl (lifecycle true) () :=
  ⟨to_other_sphere transmitted, resourceInvariant_excludes_improperResourceControl _
    (fun _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)⟩

end CWE.WebRedirect.Examples
