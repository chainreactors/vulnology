import Vulnology.CWE.HashSalt

namespace VulnologyTests.Proofs.HashSalt

theorem case_759_no_salt_excludes_760 : (
open CWE CWE.HashSalt in ∀ {O S R V L Q : Type} {m : Use O S R V} {a : Origin O S V L Q} {o s}, OneWayHashWithoutSalt m o s → ¬ OneWayHashWithPredictableSalt m a o s
) :=
CWE.HashSalt.distinct

theorem case_759_complete_absence : (
open CWE CWE.HashSalt in ∀ e : Record, OneWayHashWithoutSalt e.use () () ↔ e.generated = true ∧ e.protectedInput = true ∧ e.salt = none
) :=
CWE.HashSalt.Record.absent_iff

theorem case_760_certain_public_literal : (
open CWE CWE.HashSalt in ∀ e : Record, OneWayHashWithPredictableSalt e.use literalOrigin () () ↔ e.generated = true ∧ e.protectedInput = true ∧ e.salt.isSome = true
) :=
CWE.HashSalt.Record.public_literal_iff

end VulnologyTests.Proofs.HashSalt
