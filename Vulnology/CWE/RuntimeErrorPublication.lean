import Vulnology.CWE.ErrorMessageProvenanceModel

namespace CWE.RuntimeErrorPublication

inductive Boundary where | servlet | javaRuntime
  deriving DecidableEq

structure Model (O A I Op C P : Type) where
  provenance : ErrorMessageProvenance O A I Op C
  escapes : Boundary → O → Op → C → Prop
  reports : O → Op → C → A → Prop
  obtainable : O → A → P → I → Prop
  authorization : P → I → Option Bool

def Model.exposure (m : Model O A I Op C P) : InformationExposure O A I P :=
  ⟨m.provenance.insertion.content, m.obtainable, m.authorization⟩

def finding (b : Boundary) (m : Model O A I Op C P) (o : O) (recipient : P) : Prop :=
  ∃ a i op c, m.provenance.insertion.content.SensitiveAt o a i ∧
    m.provenance.insertion.generatedError o a ∧ m.provenance.performs o op ∧
    m.escapes b o op c ∧ m.reports o op c a ∧ m.obtainable o a recipient i

/-- The independent evidence concerns the particular error artifact that reports the escaping condition. -/
def ExternalAt (m : Model O A I Op C P) (o : O) : Prop :=
  ∀ op c a, m.reports o op c a → m.provenance.externallyGenerates o op a ∧
    m.provenance.notDirectlyGeneratedOrControlled o op a

theorem to_211 {b} {m : Model O A I Op C P} {o p}
    (bad : finding b m o p) (external : ExternalAt m o) : ExternallyGeneratedSensitiveError m.provenance o := by
  rcases bad with ⟨a,i,op,c,content,generated,performs,_,reported,_⟩
  exact ⟨a,i,op,content,generated,performs,external op c a reported⟩

theorem to_200 {b} {m : Model O A I Op C P} {o p} (bad : finding b m o p)
    (denied : ∀ a i, m.provenance.insertion.content.SensitiveAt o a i →
      m.obtainable o a p i → m.authorization p i = some false) : ExposureOfSensitiveInformation m.exposure o := by
  rcases bad with ⟨a,i,_,_,content,_,_,_,_,available⟩
  exact ⟨a,i,p,content,available,denied a i content available⟩

end CWE.RuntimeErrorPublication

namespace CWE
abbrev ServletRuntimeSensitiveError (m : RuntimeErrorPublication.Model O A I Op C P) (o : O) (p : P) :=
  RuntimeErrorPublication.finding .servlet m o p
abbrev JavaRuntimeSensitiveError (m : RuntimeErrorPublication.Model O A I Op C P) (o : O) (p : P) :=
  RuntimeErrorPublication.finding .javaRuntime m o p
end CWE
