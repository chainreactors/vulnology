import Vulnology.CWE.SignalHandlerCode

/-! CWE-831 is structural: distinct signals associated with one defined
handler. This can be intentional and safe. Simultaneous registration, delivery,
reentry and a race are not additional classification requirements. -/
namespace CWE

abbrev MultipleSignalsSameHandler
    (m : SignalHandlerCode Handler Signal Sequence Function) (handler : Handler) : Prop :=
  m.inScope handler ∧ m.defined handler ∧
    ∃ first second, first ≠ second ∧ m.associated handler first ∧ m.associated handler second

theorem one_signal_excludes_multiple_signals
    {m : SignalHandlerCode Handler Signal Sequence Function} {handler}
    (unique : ∀ first second,
      m.associated handler first → m.associated handler second → first = second) :
    ¬ MultipleSignalsSameHandler m handler := by
  rintro ⟨_,_,first,second,different,left,right⟩
  exact different (unique first second left right)

end CWE
