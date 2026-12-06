import Vulnology.CWE.CryptographicMethod
import Vulnology.CWE.ProtectionMechanism

namespace CWE.CryptographicMethod

variable {A P B T C Path : Type}

/-- A sufficient defense for this particular threat must protect the product
even under its selected method. This premise accounts for every alternative. -/
theorem protection (use : Use A P B) (reviews : List (Review A P B))
    (m : Protection Path T C) (path : Path) (threat : T) (needed : m.required path threat)
    (guarantee : ∀ c, m.definedFor c threat → m.applied c path → m.sufficient c path threat →
      ∀ row ∈ reviews, use.selected = some row.subject → row.basis ∈ use.applicable → row.status.adverse = false)
    (bad : UseOfBrokenOrRiskyCryptographicAlgorithm use reviews) : ProtectionMechanismFailure m path threat := by
  obtain ⟨row, member, used, applicable, adverse⟩ := bad
  refine ⟨needed, ?_⟩
  rintro ⟨c, defined, applied, sufficient⟩
  exact Bool.noConfusion (adverse.symm.trans (guarantee c defined applied sufficient row member used applicable))

theorem alternative_defense (use : Use A P B) (reviews : List (Review A P B))
    (bad : UseOfBrokenOrRiskyCryptographicAlgorithm use reviews) :
    ∃ m : Protection Unit Unit Bool, UseOfBrokenOrRiskyCryptographicAlgorithm use reviews ∧
      m.required () () ∧ ¬ ProtectionMechanismFailure m () () := by
  let m : Protection Unit Unit Bool := ⟨fun _ _ => True, fun _ _ => True, fun _ _ => True, fun c _ _ => c = true⟩
  exact ⟨m, bad, trivial, Protection.effective (m := m) (c := true) trivial trivial rfl⟩

end CWE.CryptographicMethod
