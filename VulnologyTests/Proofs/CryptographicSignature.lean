import Vulnology.CWE.CryptographicSignature

namespace VulnologyTests.Proofs.CryptographicSignature

theorem case_347_observed_omission : (
open CWE in ∀ {R D S C : Type} {m : SignatureVerification R D S C} {r d s}, m.received r → m.signatureFor r d s → m.observed r d s none → ImproperVerificationOfCryptographicSignature m r
) :=
by apply CWE.SignatureVerification.omitted

theorem case_347_unobserved : (
open CWE in ∀ {R D S C : Type} {m : SignatureVerification R D S C} {r}, (∀ d s actual, ¬ m.observed r d s actual) → ¬ ImproperVerificationOfCryptographicSignature m r
) :=
by apply CWE.SignatureVerification.unobserved

end VulnologyTests.Proofs.CryptographicSignature
