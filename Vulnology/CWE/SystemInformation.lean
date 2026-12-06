import Vulnology.CWE.DisclosureCondition

namespace CWE

structure SystemInformation (O I R System Level : Type) where
  systemData : O → I → System → Prop
  product : O → R
  accessLevel : O → System → R → Option Level

/-- Compare the two known access levels on the same underlying system. The
catalogue requires a difference; there is no assumed ordering of levels. -/
def ExposureOfSensitiveSystemInformation (m : InformationExposure O A I R)
    (policy : SystemInformation O I R System Level) (o : O) : Prop :=
  m.DisclosesWhere o fun actor info auth => auth = some false ∧
    ∃ system recipientLevel productLevel, policy.systemData o info system ∧
      policy.accessLevel o system actor = some recipientLevel ∧
      policy.accessLevel o system (policy.product o) = some productLevel ∧ recipientLevel ≠ productLevel

theorem SystemInformation.exposure {m : InformationExposure O A I R}
    {policy : SystemInformation O I R System Level} {o}
    (bad : ExposureOfSensitiveSystemInformation m policy o) : ExposureOfSensitiveInformation m o :=
  InformationExposure.exposure_of_denial bad (fun _ _ h => h.1)

theorem SystemInformation.equal_access_excludes {m : InformationExposure O A I R}
    {policy : SystemInformation O I R System Level} {o}
    (equal : ∀ info system actor, policy.systemData o info system →
      policy.accessLevel o system actor = policy.accessLevel o system (policy.product o)) :
    ¬ ExposureOfSensitiveSystemInformation m policy o := by
  rintro ⟨_, info, actor, _, _, _, system, _, _, data, recipient, product, different⟩
  exact different (Option.some.inj (recipient.symm.trans ((equal info system actor data).trans product)))

end CWE
