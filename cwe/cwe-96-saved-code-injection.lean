/-! CWE-96, Base. Unneutralized code syntax is inserted into an executable
resource such as a library, configuration file or template. -/
namespace CWE

abbrev SavedCodeInjection (c : CodeFlow Input Wire Meaning) (input : Input) : Prop :=
  CodeInjection c input ∧ c.use input = .savedExecutable

theorem savedCodeInjection_implies_codeInjection
    {c : CodeFlow Input Wire Meaning} {input : Input}
    (h : SavedCodeInjection c input) : CodeInjection c input := h.1

end CWE
