import Vulnology.CWE.DirectoryQuery

namespace VulnologyTests.Proofs.DirectoryQuery

theorem case_90_changed_equality : (
open CWE CWE.DirectoryQuery in LDAPInjection (differentAssertion.query language) ()
) :=
by decide

theorem case_90_preserved : (
open CWE CWE.DirectoryQuery in let e := {differentAssertion with decoded := differentAssertion.intended}; ¬ LDAPInjection (e.query language) ()
) :=
by decide

theorem case_90_internal : (
open CWE CWE.DirectoryQuery in let e := {differentAssertion with external := false}; ¬ LDAPInjection (e.query language) ()
) :=
by decide

theorem case_90_ordinary_value : (
open CWE CWE.DirectoryQuery in let e := {differentAssertion with special := false}; ¬ LDAPInjection (e.query language) ()
) :=
by decide

theorem case_90_not_constructed : (
open CWE CWE.DirectoryQuery in let e := {differentAssertion with constructed := false}; ¬ LDAPInjection (e.query language) ()
) :=
by decide

theorem case_90_no_downstream : (
open CWE CWE.DirectoryQuery in let e := {differentAssertion with downstream := false}; ¬ LDAPInjection (e.query language) ()
) :=
by decide

theorem case_90_to_943 : (
open CWE CWE.DirectoryQuery in ∀ {I W M : Type} {q : QueryFlow I W M} {i}, LDAPInjection q i → QueryInjection q i
) :=
CWE.DirectoryQuery.to_943

theorem case_90_other_language : (
open CWE CWE.DirectoryQuery in QueryInjection (differentAssertion.query .sql) () ∧ ¬ LDAPInjection (differentAssertion.query .sql) ()
) :=
CWE.DirectoryQuery.other_query_language

theorem case_90_upstream_special : (
open CWE CWE.DirectoryQuery in ∀ {I W M : Type} {q : QueryFlow I W M} {i}, LDAPInjection q i → ImproperSpecialElementNeutralization q.elements i
) :=
CWE.DirectoryQuery.upstream_special_change

end VulnologyTests.Proofs.DirectoryQuery
