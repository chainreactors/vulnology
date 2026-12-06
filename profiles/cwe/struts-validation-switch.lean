namespace CWE.Struts

/-- An automatic validation dispatch for an action with an attached form bean. -/
structure Dispatch where
  automatic : Prop
  setting : Option Bool

end CWE.Struts

namespace CWE

def StrutsValidatorTurnedOff (d : Struts.Dispatch) : Prop := d.automatic ∧ d.setting = some false

theorem Struts.enabled_dispatch {d : Dispatch} (on : d.setting = some true) : ¬ StrutsValidatorTurnedOff d :=
  fun h => Bool.noConfusion (Option.some.inj (on.symm.trans h.2))

end CWE
