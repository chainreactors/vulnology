import Vulnology.CWE.RootWorkingDirectory

namespace VulnologyTests.Proofs.RootWorkingDirectory

theorem case_243_no_followup : (
open CWE CWE.RootWorkingDirectory in let e : Trace Nat := ⟨1,some 2,some []⟩; CreationOfChrootJailWithoutChangingWorkingDirectory e
) :=
by decide

theorem case_243_only_failures : (
open CWE CWE.RootWorkingDirectory in let e : Trace Nat := ⟨1,some 2,some [none,none]⟩; CreationOfChrootJailWithoutChangingWorkingDirectory e
) :=
by decide

theorem case_243_eventual_change : (
open CWE CWE.RootWorkingDirectory in let e : Trace Nat := ⟨1,some 2,some [none,some 2]⟩; ¬ CreationOfChrootJailWithoutChangingWorkingDirectory e
) :=
by decide

theorem case_243_reaffirmed_directory : (
open CWE CWE.RootWorkingDirectory in let e : Trace Nat := ⟨2,some 2,some [some 2]⟩; ¬ CreationOfChrootJailWithoutChangingWorkingDirectory e
) :=
by decide

theorem case_243_root_failed : (
open CWE CWE.RootWorkingDirectory in let e : Trace Nat := ⟨1,none,some []⟩; ¬ CreationOfChrootJailWithoutChangingWorkingDirectory e
) :=
by decide

theorem case_243_unobserved_suffix : (
open CWE CWE.RootWorkingDirectory in let e : Trace Nat := ⟨1,some 2,none⟩; ¬ CreationOfChrootJailWithoutChangingWorkingDirectory e
) :=
by decide

theorem case_243_retains_identity : (
open CWE CWE.RootWorkingDirectory in ∀ {D : Type} {e : Trace D}, CreationOfChrootJailWithoutChangingWorkingDirectory e → e.finalDirectory = some e.before
) :=
CWE.RootWorkingDirectory.retained

theorem case_243_to_573 : (
open CWE CWE.RootWorkingDirectory in ∀ {D : Type} {e : Trace D} {required : Bool}, CreationOfChrootJailWithoutChangingWorkingDirectory e → required = true → ImproperFollowingOfSpecificationByCaller (caller e required) ()
) :=
CWE.RootWorkingDirectory.to_573

theorem case_243_without_specification : (
open CWE CWE.RootWorkingDirectory in CreationOfChrootJailWithoutChangingWorkingDirectory alreadyAtRoot ∧ ¬ ImproperFollowingOfSpecificationByCaller (caller alreadyAtRoot false) ()
) :=
CWE.RootWorkingDirectory.no_requirement

theorem case_243_to_669 : (
open CWE CWE.RootWorkingDirectory in ∀ {D G A B : Type} {e : Trace D} {t : SphereTransfer G A D B} {a : A} {b : B}, CreationOfChrootJailWithoutChangingWorkingDirectory e → t.across → (∀ d, e.finalDirectory = some d → t.crossed d) → ¬ t.control.provided false t.destination a e.before b → (∀ d, e.finalDirectory = some d → t.control.provided true t.destination a d b) → t.control.intended true t.destination a e.before b = some false → IncorrectResourceTransferBetweenSpheres t
) :=
CWE.RootWorkingDirectory.to_669

theorem case_243_without_transfer : (
open CWE CWE.RootWorkingDirectory in ∀ {G A B : Type} (t : SphereTransfer G A Nat B), (∀ g a r b, t.crossed r → t.control.provided true g a r b → t.control.provided false g a r b) → CreationOfChrootJailWithoutChangingWorkingDirectory alreadyAtRoot ∧ ¬ IncorrectResourceTransferBetweenSpheres t
) :=
CWE.RootWorkingDirectory.without_new_control

end VulnologyTests.Proofs.RootWorkingDirectory
