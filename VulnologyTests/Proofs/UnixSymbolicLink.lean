import Vulnology.CWE.UnixSymbolicLink

namespace VulnologyTests.Proofs.UnixSymbolicLink

theorem case_61_to_59 : (
open CWE CWE.LinkExamples in
∀ {R N O L : Type} {m : LinkAccess R N O L} {opens : R → N → O → Prop} {r : R}, UnixSymbolicLinkFollowing m opens r → ImproperLinkResolution m r
) :=
CWE.UnixSymbolicLink.to_59

theorem case_61_intended_open : (
open CWE CWE.LinkExamples in
∀ {R N O L : Type} {m : LinkAccess R N O L} {opens : R → N → O → Prop} {r : R}, (∀ n target, opens r n target → m.reference.intended r target) → ¬ UnixSymbolicLinkFollowing m opens r
) :=
CWE.UnixSymbolicLink.excluded_by_open_target

theorem case_61_symbolic_open : (
open CWE CWE.LinkExamples in
UnixSymbolicLinkFollowing (unguarded .unix) (fun _ _ _ => True) "symbolic"
) :=
CWE.UnixSymbolicLink.symbolic_open

theorem case_61_non_open : (
open CWE CWE.LinkExamples in
ImproperLinkResolution (unguarded .unix) "symbolic" ∧ ¬ UnixSymbolicLinkFollowing (unguarded .unix) (fun _ _ _ => False) "symbolic"
) :=
CWE.UnixSymbolicLink.non_open_boundary

theorem case_61_hard_link : (
open CWE CWE.LinkExamples in
ImproperLinkResolution (unguarded .unix) "hard" ∧ ¬ UnixSymbolicLinkFollowing (unguarded .unix) (fun _ _ _ => True) "hard"
) :=
CWE.UnixSymbolicLink.hard_link_boundary

end VulnologyTests.Proofs.UnixSymbolicLink
