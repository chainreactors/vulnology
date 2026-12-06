import Vulnology.Theories.Material
import Vulnology.CWE.PrivilegedApi
import Vulnology.CWE.ApiControlSource
import Vulnology.CWE.CallerSpecificationRequirement

namespace CWE.PrivilegedAPI.Source

structure Duty where
  clause : String
  satisfied : Option Bool
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  callee : String
  callSite : Nat
  documentRevision : String
  requirement : CallerSpecification.Requirement.Receipt
  ordinary : Option (List String)
  needed : Option (List String)
  enteredInScenario : Option Bool
  otherDuties : Option (List Duty)
  deriving Lean.FromJson

structure Materials where
  call : APIControlSource.Materials
  control : APIControlSource.Review

inductive Error where
  | call (reason : APIControlSource.Error) | requirement (reason : CallerSpecification.Requirement.Failure)
  | differentCall | differentEdition | unsupportedContract | unknownAuthority | unknownEntry
  | unknownDuties | unknownDuty (clause : String)
  deriving DecidableEq

structure Evidence where
  ordinary : List String
  needed : List String
  entered : Bool
  duties : List (String × Bool)

def Evidence.use (e : Evidence) := observed e.ordinary e.needed e.entered .platform e.duties

def validNames (names : List String) := names.Nodup && !names.any String.isEmpty

def inspect (m : Materials) (src sr rr : String) (a : Review) : Except Error Evidence := do
  let e ← (APIControlSource.literal.inspect m.call src sr rr m.control).mapError Error.call
  if a.scope != m.control.scope || a.callee != e.terms.entry || a.callSite != m.call.report.call.start_byte then
    throw .differentCall
  if a.documentRevision != m.call.documentRevision then throw .differentEdition
  let usage := m.control.scope.callable ++ "/" ++ a.callee ++ "@" ++ toString a.callSite
  let required ← (a.requirement.read a.scope usage ⟨.platform,e.terms.standard,e.terms.edition⟩
    m.call.document).mapError Error.requirement
  if !e.terms.control || e.terms.atValue != .defined || e.terms.otherwise != .undefined then throw .unsupportedContract
  let ordinary ← CheckedInput.require .unknownAuthority a.ordinary
  let needed ← CheckedInput.require .unknownAuthority a.needed
  if !validNames ordinary || !validNames needed then throw .unknownAuthority
  let entered ← CheckedInput.require .unknownEntry a.enteredInScenario
  let others ← CheckedInput.require .unknownDuties a.otherDuties
  let clause := "parameter/" ++ e.terms.parameter
  if !validNames (clause :: others.map (·.clause)) then throw .unknownDuties
  let duties ← others.mapM fun d => do return (d.clause,← CheckedInput.require (.unknownDuty d.clause) d.satisfied)
  return ⟨ordinary,needed,entered,if required then (clause,e.operand == e.expected) :: duties else duties⟩

def rule : SourceInspection.Rule Materials Review Error Evidence where
  inspect := inspect
  meaning e := IncorrectUseOfPrivilegedAPIs e.use
  decideMeaning e := decidable_of_iff _ (observed_iff e.ordinary e.needed e.entered .platform e.duties).symm

end CWE.PrivilegedAPI.Source
