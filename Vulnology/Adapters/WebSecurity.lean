import Vulnology.Core.Verify
import Vulnology.CWE.WebPageGeneration
import Vulnology.CWE.ServerRetrieval
import Vulnology.CWE.BrowserRequestIntent

namespace Vulnology.Adapters.WebSecurity

open CWE Vulnology.Core

/-! ### CWE-79: Cross-site Scripting (Improper Neutralization During Web Page Generation) -/

structure XSSEvidence where
  inScope : Bool
  received : Bool
  externallyInfluenced : Bool
  constructed : Bool
  containsSpecialElement : Bool
  preservesIntendedMeaning : Bool
  crossPrincipal : Bool
  browserActiveControl : Bool
  deriving DecidableEq, Repr

def XSSEvidence.toWebPage (e : XSSEvidence) : WebPageGeneration Unit Unit Unit Bool where
  elements := {
    flow := {
      inScope := fun _ => e.inScope = true
      produced := fun _ _ => True
      interpret := fun _ _ => True
      acceptable := fun _ _ => e.preservesIntendedMeaning = true
    }
    received := fun _ => e.received = true
    externallyInfluenced := fun _ => e.externallyInfluenced = true
    constructed := fun _ => e.constructed = true
    special := fun _ _ => e.containsSpecialElement = true
    intended := fun _ _ => e.preservesIntendedMeaning = true
  }
  contributes := fun author _ _ => author = false
  servedTo := fun _ reader => if e.crossPrincipal then reader = true else reader = false
  browserControl := fun _ _ _ _ => e.browserActiveControl = true

def checkXSS (e : XSSEvidence) : Bool :=
  e.inScope && e.received && e.externallyInfluenced && e.constructed &&
    e.containsSpecialElement && !e.preservesIntendedMeaning &&
    e.crossPrincipal && e.browserActiveControl

theorem checkXSS_sound (e : XSSEvidence) :
    checkXSS e = true ↔ ImproperNeutralizationDuringWebPageGeneration e.toWebPage () := by
  cases e with
  | mk inScope recv ext cons spec pres cross ctrl =>
    cases inScope <;> cases recv <;> cases ext <;> cases cons <;>
      cases spec <;> cases pres <;> cases cross <;> cases ctrl <;>
      simp [checkXSS, ImproperNeutralizationDuringWebPageGeneration, InjectionInContext,
        SpecialElementChange, WebPageGeneration.context, XSSEvidence.toWebPage]
    exact ⟨some (), (), rfl⟩

instance : DecidableWeakness XSSEvidence (fun e => ImproperNeutralizationDuringWebPageGeneration e.toWebPage ()) where
  check := checkXSS
  sound := checkXSS_sound

theorem lift_79_to_74 {e : XSSEvidence} (h : ImproperNeutralizationDuringWebPageGeneration e.toWebPage ()) :
    DownstreamInjection e.toWebPage.elements () :=
  WebPageGeneration.to_downstream h

theorem lift_74_to_138 {e : XSSEvidence} (h : DownstreamInjection e.toWebPage.elements ()) :
    ImproperSpecialElementNeutralization e.toWebPage.elements () :=
  h.1

/-! ### CWE-918: Server-Side Request Forgery (SSRF) -/

structure SSRFEvidence where
  isServer : Bool
  receivedUrl : Bool
  fetchedDestination : Bool
  destinationExpected : Bool
  admitsUnintendedDestination : Bool
  deriving DecidableEq, Repr

def SSRFEvidence.toModel (e : SSRFEvidence) : ServerRetrieval.Model Unit Unit Unit Bool Unit where
  server := fun _ => e.isServer = true
  received := fun _ _ _ => e.receivedUrl = true
  resolved := fun _ _ d => d = false ∧ e.fetchedDestination = true
  retrieved := fun _ _ d _ => d = false ∧ e.fetchedDestination = true
  admitted := fun _ _ d => if d then e.admitsUnintendedDestination = true else e.fetchedDestination = true
  expected := fun _ d => if d then False else e.destinationExpected = true

def checkSSRF (e : SSRFEvidence) : Bool :=
  e.isServer && e.receivedUrl && e.fetchedDestination &&
    (!e.destinationExpected || e.admitsUnintendedDestination)

theorem checkSSRF_sound (e : SSRFEvidence) :
    checkSSRF e = true ↔ ServerSideRequestForgery e.toModel () := by
  cases e with
  | mk srv recv fetch exp unint =>
    cases srv <;> cases recv <;> cases fetch <;> cases exp <;> cases unint <;>
      simp [checkSSRF, ServerSideRequestForgery, ServerRetrieval.Model.fetched,
        ServerRetrieval.Model.ensures, SSRFEvidence.toModel]

instance : DecidableWeakness SSRFEvidence (fun e => ServerSideRequestForgery e.toModel ()) where
  check := checkSSRF
  sound := checkSSRF_sound

/-! ### CWE-352: Cross-Site Request Forgery (CSRF Intent Failure) -/

structure CSRFEvidence where
  isWeb : Bool
  inScope : Bool
  received : Bool
  mustValidate : Bool
  userIntended : Bool
  unauthorizedInitiator : Bool
  csrfCheck : Option Bool
  deriving DecidableEq, Repr

def CSRFEvidence.toIntent (e : CSRFEvidence) : BrowserRequest.Intent Unit Unit Unit Unit where
  web := fun _ => e.isWeb = true
  site := {
    inScope := fun _ => e.inScope = true
    received := fun _ => e.received = true
    mustValidate := fun _ => e.mustValidate = true
    check := fun _ => e.csrfCheck
  }
  sender := fun _ => ()
  action := fun _ => ()
  intended := fun _ _ _ => e.userIntended = true
  initiation := {
    inScope := fun _ => e.inScope = true
    intended := fun _ => e.unauthorizedInitiator = false
    specified := fun _ => False
    effective := fun _ => e.unauthorizedInitiator = true
  }

def checkCSRF (e : CSRFEvidence) : Bool :=
  e.isWeb && e.inScope && e.received && e.mustValidate && e.unauthorizedInitiator &&
    match e.csrfCheck with
    | none => true
    | some true => !e.userIntended
    | some false => false

theorem checkCSRF_sound (e : CSRFEvidence) :
    checkCSRF e = true ↔ e.toIntent.failure () := by
  cases e with
  | mk web inScope recv must intd unauth chk =>
    cases web <;> cases inScope <;> cases recv <;> cases must <;> cases intd <;> cases unauth <;>
      cases chk with
      | none =>
        simp [checkCSRF, BrowserRequest.Intent.failure, BrowserRequest.Intent.validation,
          InputValidation.Applies, UnauthorizedAccess, Decision.Sound, CSRFEvidence.toIntent]
      | some d =>
        cases d <;>
          simp [checkCSRF, BrowserRequest.Intent.failure, BrowserRequest.Intent.validation,
            InputValidation.Applies, UnauthorizedAccess, Decision.Sound, CSRFEvidence.toIntent]

instance : DecidableWeakness CSRFEvidence (fun e => e.toIntent.failure ()) where
  check := checkCSRF
  sound := checkCSRF_sound

end Vulnology.Adapters.WebSecurity
