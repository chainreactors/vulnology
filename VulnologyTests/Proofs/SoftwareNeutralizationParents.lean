import Vulnology.CWE.SoftwareNeutralizationParents

namespace VulnologyTests.Proofs.SoftwareNeutralizationParents

theorem case_93_to_74_transfer : (
open CWE CWE.SoftwareNeutralizationParents in ∀ {Input Wire Meaning Token : Type} {m : CRLFNeutralization Input Wire Meaning Token} {input : Input} (child : ImproperCRLFNeutralization m input) (external : m.use.boundary.elements.externallyInfluenced input) (constructed : m.use.boundary.elements.constructed input) (changes : ∀ wire use start length, m.use.ResidualAt input wire use start length → m.HasCRLF wire use → m.crlfUses input wire use → ∃ outcome, SpecialElementChange m.use.boundary.elements input wire outcome), DownstreamInjection m.use.boundary.elements input
) :=
@CWE.SoftwareNeutralizationParents.crlfNeutralization_implies_downstreamInjection

theorem case_93_to_74_boundary : (
open CWE CWE.SoftwareNeutralizationParents in DownstreamInjection unitSpecialFlow () ∧ ¬ ImproperCRLFNeutralization noCRLFModel ()
) :=
CWE.SoftwareNeutralizationParents.downstreamInjection_without_crlf_boundary

theorem case_94_to_913_transfer : (
open CWE CWE.SoftwareNeutralizationParents in ∀ {Input Wire Meaning Resource : Type} {c : CodeFlow Input Wire Meaning} {a : CodeResourceAccess Resource} {managed : Resource → Prop} {input : Input} {resource : Resource} (child : CodeInjection c input) (isManaged : managed resource) (bridge : DownstreamInjection c.elements input → (∃ wire outcome, SpecialElementChange c.elements input wire outcome ∧ c.reaches input wire (c.use input)) → a.unrestricted resource), ImproperControlOfDynamicallyManagedCodeResources a managed resource
) :=
@CWE.SoftwareNeutralizationParents.codeInjection_implies_dynamicCodeResourceControl

theorem case_94_to_913_boundary : (
open CWE CWE.SoftwareNeutralizationParents in ImproperControlOfDynamicallyManagedCodeResources unitUnrestrictedCode (fun _ => True) () ∧ ¬ CodeInjection safeCodeFlow ()
) :=
CWE.SoftwareNeutralizationParents.dynamicCodeResource_without_codeInjection_boundary

theorem case_113_to_436_transfer : (
open CWE CWE.SoftwareNeutralizationParents in ∀ {Input Wire Meaning Token Agent Context Entity Behavior State : Type} {m : HTTPHeaderNeutralization Input Wire Meaning Token Agent} {i : InterpretingInteraction Context Entity Behavior Input State} {input : Input} {context : Context} (child : ImproperHTTPHeaderNeutralization m input) (bridge : ∀ agent direction wire use start length, m.fromAgent input start length agent → m.includedInHeaders input wire use direction → m.use.ResidualAt input wire use start length → m.headerUses input wire use direction → InterpretationConflict i context), InterpretationConflict i context
) :=
@CWE.SoftwareNeutralizationParents.httpHeaderNeutralization_implies_interpretationConflict

theorem case_113_to_436_boundary : (
open CWE CWE.SoftwareNeutralizationParents in InterpretationConflict unitInterpretationConflict () ∧ ¬ ImproperHTTPHeaderNeutralization noHttpHeaderModel ()
) :=
CWE.SoftwareNeutralizationParents.interpretationConflict_without_httpHeader_boundary

theorem case_182_to_790_transfer : (
open CWE CWE.SoftwareNeutralizationParents in ∀ {Request Value Input Wire Meaning : Type} {d : DataFilter Request Value} {f : SpecialElementFiltering Input Wire Meaning} {request : Request} {input : Input} (child : UnsafeDataCollapse d request) (bridge : d.transformation.inScope request → d.transformation.Applied request → d.reduces request (d.transformation.input request) (d.transformation.output request) → ¬ d.transformation.required request (d.transformation.output request) → ImproperSpecialElementFiltering f input), ImproperSpecialElementFiltering f input
) :=
@CWE.SoftwareNeutralizationParents.unsafeDataCollapse_implies_improperFiltering

theorem case_182_to_790_boundary : (
open CWE CWE.SoftwareNeutralizationParents in ImproperSpecialElementFiltering unitBadFiltering () ∧ ¬ UnsafeDataCollapse noReduceFilter ()
) :=
CWE.SoftwareNeutralizationParents.improperFiltering_without_unsafeCollapse_boundary

theorem case_422_to_420_transfer : (
open CWE CWE.SoftwareNeutralizationParents in ∀ {E L S Ch Op T K : Type} {m : WindowMessages.Model E L S} {c : FunctionChannels Ch Op T K} {p a : Ch} {f : Op} (child : UnprotectedWindowsMessagingChannel m) (bridge : m.elevated → ∀ e s, m.windowMessage e → m.trust.locationGrantsControl e (m.trust.location e) → m.lowerPrivileged s → m.trust.exposed e s → UnprotectedAlternateChannel c p a f), UnprotectedAlternateChannel c p a f
) :=
@CWE.SoftwareNeutralizationParents.windowsMessaging_implies_unprotectedAlternateChannel

theorem case_422_to_420_boundary : (
open CWE CWE.SoftwareNeutralizationParents in UnprotectedAlternateChannel unitAltChannels false true () ∧ ¬ UnprotectedWindowsMessagingChannel nonElevatedWindows
) :=
CWE.SoftwareNeutralizationParents.alternateChannel_without_windowsMessaging_boundary

end VulnologyTests.Proofs.SoftwareNeutralizationParents
