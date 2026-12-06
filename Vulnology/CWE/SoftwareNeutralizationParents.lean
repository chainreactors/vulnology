import Vulnology.CWE.CWE93CrlfNeutralization
import Vulnology.CWE.NeutralizationModel
import Vulnology.CWE.DynamicallyManagedResource
import Vulnology.CWE.CWE113HttpHeaderNeutralization
import Vulnology.CWE.InteractionWeaknesses
import Vulnology.Mod.DataTransformation
import Vulnology.Mod.SpecialElementFiltering
import Vulnology.CWE.WindowMessages
import Vulnology.CWE.FunctionChannels

/-! Parent-relation transfers and separation boundaries for neutralization,
injection, data-collapse, and alternate-channel weaknesses
(CWE-93, 94, 113, 182, 422). -/
namespace CWE.SoftwareNeutralizationParents

open CWE

/-! ### CWE-93 -> CWE-74 -/

theorem crlfNeutralization_implies_downstreamInjection
    {Input Wire Meaning Token : Type}
    {m : CRLFNeutralization Input Wire Meaning Token} {input : Input}
    (child : ImproperCRLFNeutralization m input)
    (external : m.use.boundary.elements.externallyInfluenced input)
    (constructed : m.use.boundary.elements.constructed input)
    (changes : ∀ wire use start length,
      m.use.ResidualAt input wire use start length → m.HasCRLF wire use → m.crlfUses input wire use →
      ∃ outcome, SpecialElementChange m.use.boundary.elements input wire outcome) :
    DownstreamInjection m.use.boundary.elements input := by
  rcases child with ⟨hScope, hRec, wire, use, start, length, hRes, hCRLF, hUse⟩
  rcases changes wire use start length hRes hCRLF hUse with ⟨outcome, hChange⟩
  exact ⟨⟨hScope, hRec, wire, outcome, hChange⟩, external, constructed⟩

private abbrev unitSpecialFlow : SpecialElementFlow Unit Unit Unit where
  flow := {
    inScope _ := True
    produced _ _ := True
    interpret _ _ := True
    acceptable _ _ := False
  }
  received _ := True
  intended _ _ := False
  special _ _ := True
  externallyInfluenced _ := True
  constructed _ := True

private abbrev noCRLFModel : CRLFNeutralization Unit Unit Unit Nat where
  use := {
    boundary := {
      elements := unitSpecialFlow
      source _ := []
      tokens _ := []
      parse _ := ⟨none, []⟩
      requiresNeutralization _ _ _ _ := False
      originates _ _ _ _ _ := False
    }
    usedAsControl _ _ _ := False
  }
  carriageReturn := 13
  lineFeed := 10
  crlfUses _ _ _ := False

theorem downstreamInjection_without_crlf_boundary :
    DownstreamInjection unitSpecialFlow () ∧ ¬ ImproperCRLFNeutralization noCRLFModel () := by
  refine ⟨⟨⟨trivial, trivial, (), none, trivial, trivial, trivial, fun h => h⟩, trivial, trivial⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, hUse⟩
  exact hUse

/-! ### CWE-94 -> CWE-913 -/

theorem codeInjection_implies_dynamicCodeResourceControl
    {Input Wire Meaning Resource : Type}
    {c : CodeFlow Input Wire Meaning} {a : CodeResourceAccess Resource}
    {managed : Resource → Prop} {input : Input} {resource : Resource}
    (child : CodeInjection c input)
    (isManaged : managed resource)
    (bridge : DownstreamInjection c.elements input →
      (∃ wire outcome, SpecialElementChange c.elements input wire outcome ∧
        c.reaches input wire (c.use input)) →
      a.unrestricted resource) :
    ImproperControlOfDynamicallyManagedCodeResources a managed resource := by
  have hDown : DownstreamInjection c.elements input :=
    injectionInContext_implies_downstreamInjection child
  rcases child with ⟨_, _, _, _, wire, outcome, hChange, hReaches⟩
  exact ⟨isManaged, bridge hDown ⟨wire, outcome, hChange, hReaches⟩⟩

private abbrev unitUnrestrictedCode : CodeResourceAccess Unit where
  read := {
    inScope _ := True
    intended _ := False
    specified _ := False
    effective _ := True
  }
  write := {
    inScope _ := True
    intended _ := True
    specified _ := True
    effective _ := False
  }

private abbrev safeCodeFlow : CodeFlow Unit Unit Unit where
  elements := {
    flow := {
      inScope _ := True
      produced _ _ := True
      interpret _ _ := True
      acceptable _ _ := True
    }
    received _ := True
    intended _ _ := True
    special _ _ := False
    externallyInfluenced _ := True
    constructed _ := True
  }
  use _ := .generated
  reaches _ _ _ := False

theorem dynamicCodeResource_without_codeInjection_boundary :
    ImproperControlOfDynamicallyManagedCodeResources unitUnrestrictedCode (fun _ => True) () ∧
      ¬ CodeInjection safeCodeFlow () := by
  refine ⟨⟨trivial, Or.inl ⟨trivial, fun h => h, trivial⟩⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, hReaches⟩
  exact hReaches

/-! ### CWE-113 -> CWE-436 -/

theorem httpHeaderNeutralization_implies_interpretationConflict
    {Input Wire Meaning Token Agent Context Entity Behavior State : Type}
    {m : HTTPHeaderNeutralization Input Wire Meaning Token Agent}
    {i : InterpretingInteraction Context Entity Behavior Input State}
    {input : Input} {context : Context}
    (child : ImproperHTTPHeaderNeutralization m input)
    (bridge : ∀ agent direction wire use start length,
      m.fromAgent input start length agent →
      m.includedInHeaders input wire use direction →
      m.use.ResidualAt input wire use start length →
      m.headerUses input wire use direction →
      InterpretationConflict i context) :
    InterpretationConflict i context := by
  rcases child with ⟨_, _, agent, direction, wire, use, start, length, hAgent, hInc, hRes, hUse⟩
  exact bridge agent direction wire use start length hAgent hInc hRes hUse

private abbrev unitInterpretationConflict : InterpretingInteraction Unit Bool Unit Unit Bool where
  inScope _ := True
  integrates _ l r := l = false ∧ r = true
  independentlyCorrect _ _ := True
  interprets _ e _ s := s = e
  produces _ _ _ _ := True
  actsOnPerception _ _ _ _ _ _ _ := True
  correct _ _ _ _ := False

private abbrev noHttpHeaderModel : HTTPHeaderNeutralization Unit Unit Unit Nat Unit where
  use := noCRLFModel.use
  fromAgent _ _ _ _ := False
  includedInHeaders _ _ _ _ := False
  headerUses _ _ _ _ := False

theorem interpretationConflict_without_httpHeader_boundary :
    InterpretationConflict unitInterpretationConflict () ∧
      ¬ ImproperHTTPHeaderNeutralization noHttpHeaderModel () := by
  refine ⟨⟨trivial, false, true, (), false, true, (), by decide, ⟨rfl, rfl⟩, rfl, rfl,
      by decide, trivial, trivial, fun h => h⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, hAgent, _⟩
  exact hAgent

/-! ### CWE-182 -> CWE-790 -/

theorem unsafeDataCollapse_implies_improperFiltering
    {Request Value Input Wire Meaning : Type}
    {d : DataFilter Request Value}
    {f : SpecialElementFiltering Input Wire Meaning}
    {request : Request} {input : Input}
    (child : UnsafeDataCollapse d request)
    (bridge : d.transformation.inScope request → d.transformation.Applied request →
      d.reduces request (d.transformation.input request) (d.transformation.output request) →
      ¬ d.transformation.required request (d.transformation.output request) →
      ImproperSpecialElementFiltering f input) :
    ImproperSpecialElementFiltering f input := by
  rcases child with ⟨hScope, hApp, hRed, hNotReq⟩
  exact bridge hScope hApp hRed hNotReq

private abbrev unitBadFiltering : SpecialElementFiltering Unit Unit Unit where
  elements := unitSpecialFlow
  source _ := ()
  mustFilter _ := True
  applied _ _ _ := True
  forwarded _ _ := True

private abbrev noReduceFilter : DataFilter Unit Unit where
  transformation := {
    inScope _ := True
    input _ := ()
    output _ := ()
    required _ _ := True
    performed _ _ _ := True
  }
  reduces _ _ _ := False
  reductionChanges _ _ _ h := False.elim h

theorem improperFiltering_without_unsafeCollapse_boundary :
    ImproperSpecialElementFiltering unitBadFiltering () ∧
      ¬ UnsafeDataCollapse noReduceFilter () := by
  refine ⟨⟨trivial, trivial, (), trivial, trivial, none, trivial, trivial, trivial, fun h => h⟩, ?_⟩
  rintro ⟨_, _, hRed, _⟩
  exact hRed

/-! ### CWE-422 -> CWE-420 -/

theorem windowsMessaging_implies_unprotectedAlternateChannel
    {E L S Ch Op T K : Type}
    {m : WindowMessages.Model E L S}
    {c : FunctionChannels Ch Op T K} {p a : Ch} {f : Op}
    (child : UnprotectedWindowsMessagingChannel m)
    (bridge : m.elevated → ∀ e s,
      m.windowMessage e → m.trust.locationGrantsControl e (m.trust.location e) →
      m.lowerPrivileged s → m.trust.exposed e s →
      UnprotectedAlternateChannel c p a f) :
    UnprotectedAlternateChannel c p a f := by
  rcases child with ⟨hElev, e, s, hWin, hGrant, hLow, hExp⟩
  exact bridge hElev e s hWin hGrant hLow hExp

private abbrev unitAltChannels : FunctionChannels Bool Unit Unit Unit where
  primary ch _ := ch = false
  alternate ch _ := ch = true
  administration _ := True
  restricted _ := True
  defense := {
    required _ _ := True
    definedFor _ _ := True
    applied := fun _ (ch, _) => ch = false
    sufficient := fun _ (ch, _) _ => ch = false
  }
  level _ _ := True
  requirement _ := ChannelLevel.retainEach Unit

private abbrev nonElevatedWindows : WindowMessages.Model Unit Unit Unit where
  trust := {
    origin := {
      site := {
        inScope _ := True
        received _ := True
        mustValidate _ := True
        check _ := some true
      }
      source _ := ()
      validSource _ _ := True
    }
    location _ := ()
    mayPresent _ _ _ := True
    locationGrantsControl _ _ := True
  }
  windowMessage _ := True
  elevated := False
  lowerPrivileged _ := True

theorem alternateChannel_without_windowsMessaging_boundary :
    UnprotectedAlternateChannel unitAltChannels false true () ∧
      ¬ UnprotectedWindowsMessagingChannel nonElevatedWindows := by
  refine ⟨⟨by decide, rfl, rfl, ⟨(), (), trivial, rfl, rfl⟩, trivial, ?_⟩, ?_⟩
  · intro hMeets
    have hCovered : unitAltChannels.defense.Covered (true, ()) () :=
      (hMeets () ⟨trivial, ⟨(), trivial, rfl, rfl⟩⟩).2
    rcases hCovered with ⟨_, _, hApp, _⟩
    exact Bool.noConfusion hApp
  · rintro ⟨hElev, _⟩
    exact hElev

end CWE.SoftwareNeutralizationParents
