import Vulnology.CWE.ArraySentinelBoundary

namespace VulnologyTests.Proofs.ArraySentinelBoundary

theorem case_170_published_effective_end : (
open CWE CWE.ArraySentinel in ∀ (r : Report) (p : Policy), ∀ published : Prop, ImproperNeutralization (r.boundary p published) () ↔ ImproperNullTermination (r.termination p) () ∧ published
) :=
open CWE CWE.ArraySentinel in boundary_iff

theorem case_170_unpublished_output : (
open CWE CWE.ArraySentinel in ∀ (r : Report) (p : Policy), ImproperNullTermination (r.termination p) () → ¬ ImproperNeutralization (r.boundary p False) ()
) :=
open CWE CWE.ArraySentinel in fun r p _ parent => ((boundary_iff r p False).mp parent).2

theorem case_463_removal_at_required_end : (
open CWE CWE.ArraySentinel in ∀ (r : Report) (p : Policy), ∀ {published : Prop}, DeletionOfDataStructureSentinel (r.edit p) () → p.mustTerminate = true → r.position = p.intendedLength → published → ImproperNeutralization (r.boundary p published) ()
) :=
open CWE CWE.ArraySentinel in removal_of_required_end

theorem case_463_later_approved_end : (
open CWE CWE.ArraySentinel in ∀ (r : Report) (p : Policy), ∀ published : Prop, DeletionOfDataStructureSentinel (r.edit p) () → endPosition r.after = some p.intendedLength → ¬ ImproperNeutralization (r.boundary p published) ()
) :=
open CWE CWE.ArraySentinel in fun r p published _ valid parent => ((termination_iff r p).mp ((boundary_iff r p published).mp parent).1).2 valid

theorem case_464_added_upstream_end : (
open CWE CWE.ArraySentinel in ∀ (r : Report) (p : Policy), ∀ {upstream published : Prop}, AdditionOfDataStructureSentinel (r.edit p) () → p.mustTerminate = true → endPosition r.after = some r.position → r.position < p.intendedLength → upstream → published → ImproperSpecialElementNeutralization (r.elements p upstream published) ()
) :=
open CWE CWE.ArraySentinel in added_upstream_end

theorem case_464_addition_at_approved_end : (
open CWE CWE.ArraySentinel in ∀ (r : Report) (p : Policy), ∀ upstream published : Prop, AdditionOfDataStructureSentinel (r.edit p) () → endPosition r.after = some p.intendedLength → ¬ ImproperSpecialElementNeutralization (r.elements p upstream published) ()
) :=
open CWE CWE.ArraySentinel in fun r p upstream published _ => valid_end_excludes_special_change r p upstream published

end VulnologyTests.Proofs.ArraySentinelBoundary
