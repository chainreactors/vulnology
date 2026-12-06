import Vulnology.CWE.PathSpelling

/-! CWE-56, Variant. The original asterisk is interpreted as a wildcard in
the admitted path construction; at least one actual expansion result violates
the required resource policy. Expansion can have multiple distinct targets. -/
namespace CWE

abbrev WildcardPathInput (m : PathSpellingInput Request Resource) (request : Request) : Prop :=
  m.Failure (fun fragment => fragment.value = ['*']) request

end CWE
