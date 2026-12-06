import Vulnology.CWE.LiteralDelivery

namespace VulnologyTests.Proofs.LiteralDelivery

theorem case_78_selected_program_or_fixed_program_frame_change : (
open CWE CWE.LiteralDelivery in ∀ (o : Observation .argv) (special : String → Frame → Prop), OSCommandInjection (o.command special) o.input ↔ special o.input o.wire ∧ (o.decoded.control.head? ≠ o.intended.control.head? ∨ (o.decoded.control.head? = o.intended.control.head? ∧ o.decoded ≠ o.intended))
) :=
open CWE.LiteralDelivery in by
  intro o special
  rw [command_changed_iff]
  constructor
  · rintro ⟨mark, changed⟩
    by_cases program : o.decoded.control.head? = o.intended.control.head?
    · exact ⟨mark, Or.inr ⟨program, changed⟩⟩
    · exact ⟨mark, Or.inl program⟩
  · rintro ⟨mark, program | same⟩
    · exact ⟨mark, fun h => program (congrArg (fun f : Frame => f.control.head?) h)⟩
    · exact ⟨mark, same.2⟩

end VulnologyTests.Proofs.LiteralDelivery
