import Vulnology.Theories.BindingUsesSource

namespace VulnologyTests.Proofs.BindingUsesSource

theorem binding_uses_reject_incomplete_inventory_version : (
∀ (r : SourceBindingUses.Report) scope source target, r.format = "witness-binding-uses-source/1" → r.select scope source target = .error .wrongFormat
) :=
by intro r scope source target old; simp [SourceBindingUses.Report.select, old] <;> rfl

end VulnologyTests.Proofs.BindingUsesSource
