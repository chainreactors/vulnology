import Vulnology.CWE.CommunicationOrigin

namespace VulnologyTests.Proofs.CommunicationOrigin

theorem case_346_invalid_source_accepted : (
open CWE in ∀ {R P : Type} {m : OriginValidation R P} {r}, OriginValidationError m r → m.site.check r = some true → ¬ m.validSource r (m.source r)
) :=
by apply CWE.OriginValidation.invalid_of_accepted_error

theorem case_940_established_origin : (
open CWE in ∀ {R C A P : Type} {m : IncomingChannel R C A P} {r c a}, ImproperVerificationOfSourceOfCommunicationChannel m r c a → OriginValidationError m.origin (r,c,a)
) :=
by apply CWE.incoming_implies_origin

theorem case_940_data_without_inbound_channel : (
open CWE in ∃ m : IncomingChannel Unit Unit Unit Unit, OriginValidationError m.origin ((),(),()) ∧ ¬ ImproperVerificationOfSourceOfCommunicationChannel m () () ()
) :=
by apply CWE.origin_without_incoming

theorem case_941_fixed_and_input_specified : (
open CWE in ∃ fixed supplied : OutgoingChannel Bool Unit Unit Bool, (∀ input, IncorrectlySpecifiedDestinationInCommunicationChannel fixed input () ()) ∧ IncorrectlySpecifiedDestinationInCommunicationChannel supplied true () () ∧ ¬ IncorrectlySpecifiedDestinationInCommunicationChannel supplied false () ()
) :=
by apply CWE.incorrect_constant_and_supplied

end VulnologyTests.Proofs.CommunicationOrigin
