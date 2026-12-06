import Vulnology.CWE.RenderedLayerRelations

namespace VulnologyTests.Proofs.RenderedLayerRelations

theorem case_1021_shared_domain_foreign_application : (
open CWE CWE.LayerRestriction CWE.LayerRestriction.Examples in sibling.violation
) :=
by decide

theorem case_1021_same_application_foreign_domain : (
open CWE CWE.LayerRestriction CWE.LayerRestriction.Examples in otherDomain.violation
) :=
by decide

theorem case_1021_blocked_foreign_layer : (
open CWE CWE.LayerRestriction CWE.LayerRestriction.Examples in ¬ ({ sibling with rendered := false } : Observation).violation
) :=
by decide

theorem case_1021_approved_foreign_layer : (
open CWE CWE.LayerRestriction CWE.LayerRestriction.Examples in ¬ ({ sibling with approved := true } : Observation).violation
) :=
by decide

theorem case_1021_without_441 : (
open CWE CWE.LayerRestriction CWE.LayerRestriction.Examples in sibling.violation ∧ ¬ UnintendedProxyOrIntermediary passive ()
) :=
CWE.LayerRestriction.Examples.without_forwarding

theorem case_1021_without_451 : (
open CWE CWE.LayerRestriction CWE.LayerRestriction.Examples in sibling.violation ∧ ¬ MisrepresentationOfCriticalInformation publicMarker ()
) :=
CWE.LayerRestriction.Examples.without_presentation

theorem case_1021_without_610 : (
open CWE CWE.LayerRestriction CWE.LayerRestriction.Examples in sibling.violation ∧ ¬ ExternallyControlledReferenceToAnotherSphere fixedLink ()
) :=
CWE.LayerRestriction.Examples.without_reference

theorem case_1021_to_441 : (
open CWE in ∀ {O A D S M R : Type} {m : LayerRestriction O A D} {o : O} {p : Intermediary O S M R} {s : S} {msg : M} {recipient : R}, ImproperRestrictionOfRenderedUILayersOrFrames m o → p.received o s msg → (m.admitted o → p.forwarded o msg recipient) → (m.owner o ≠ m.product o → p.outside o recipient) → (¬ m.permitted o → ¬ p.preserves o s msg recipient) → UnintendedProxyOrIntermediary p o
) :=
fun bad received forward outside attribution => CWE.LayerRestriction.to_intermediary bad received forward outside attribution

theorem case_1021_to_451 : (
open CWE in ∀ {O A D  : Type} {m : LayerRestriction O A D} {o : O} {p : CriticalPresentation O} {facet : PresentationFacet} {risk : PresentationRisk}, ImproperRestrictionOfRenderedUILayersOrFrames m o → (m.web o → p.ui o) → p.critical o → (m.admitted o → ¬ m.permitted o → ¬ p.adequate o) → (m.admitted o → p.permits o facet risk) → MisrepresentationOfCriticalInformation p o
) :=
fun bad ui critical inadequate risk => CWE.LayerRestriction.to_presentation bad ui critical inadequate risk

theorem case_1021_to_610 : (
open CWE in ∀ {O A D N R : Type} {m : LayerRestriction O A D} {o : O} {c : ControlledReference O N R} {name : N} {resource : R}, ImproperRestrictionOfRenderedUILayersOrFrames m o → (m.web o → c.reference.inScope o) → c.reference.supplied o name → c.externallyControlled o name → c.reference.resolves o name resource → (m.admitted o → c.reference.uses o name resource) → (¬ m.permitted o → ¬ c.reference.intended o resource) → ExternallyControlledReferenceToAnotherSphere c o
) :=
fun bad scope supplied controlled resolves uses outside => CWE.LayerRestriction.to_reference bad scope supplied controlled resolves uses outside

end VulnologyTests.Proofs.RenderedLayerRelations
