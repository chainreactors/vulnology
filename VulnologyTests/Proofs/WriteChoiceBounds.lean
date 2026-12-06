import Vulnology.CWE.WriteChoiceBounds

namespace VulnologyTests.Proofs.WriteChoiceBounds

theorem case_123_to_787 : (
open CWE CWE.WriteChoice in ∀ {S A C D V B : Type} {m : WriteChoice S A C D V} {s a}, WriteWhatWhereCondition m s a → ∀ (b : BufferAccess C B) (address : D) (value : V) (buffer : B) (offset : Int), (¬ BufferPositionValid (b.extent buffer) offset) → (∀ c, m.available s a c → m.establishes s c address value → b.inScope c ∧ b.writes c buffer offset) → ∃ c, OutOfBoundsWrite b c
) :=
CWE.WriteChoice.to_787

theorem case_123_to_119 : (
open CWE CWE.WriteChoice in ∀ {S A C D V B : Type} {m : WriteChoice S A C D V} {s a}, WriteWhatWhereCondition m s a → ∀ (b : BufferAccess C B) (address : D) (value : V) (buffer : B) (offset : Int), (¬ BufferPositionValid (b.extent buffer) offset) → (∀ c, m.available s a c → m.establishes s c address value → b.inScope c ∧ b.writes c buffer offset) → ∃ c, ImproperBufferBounds b c
) :=
fun finding b d v buf offset outside realized => CWE.WriteChoice.to_119 (CWE.WriteChoice.to_787 finding b d v buf offset outside realized)

theorem case_123_bounds_with_missing_pair : (
open CWE CWE.WriteChoice in ∀ {S A C D V B : Type} {m : WriteChoice S A C D V} {s a} {b : BufferAccess C B} {c}, OutOfBoundsWrite b c → ∀ {d v}, (¬ m.CanStore s a d v) → OutOfBoundsWrite b c ∧ ImproperBufferBounds b c ∧ ¬ WriteWhatWhereCondition m s a
) :=
CWE.WriteChoice.bounds_with_missing_pair

end VulnologyTests.Proofs.WriteChoiceBounds
