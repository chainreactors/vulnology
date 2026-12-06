import Vulnology.CWE.LineHeaderLogProtocol
import Vulnology.CWE.SpecialElementUseBridges

/-! Actual finite decode/encode/inclusion/write examples. Generic definitions
remain independent of this finite token protocol and its stronger parser facts. -/
namespace CWE.LineHeaderLogExamples

open LineHeaderLogProtocol

/-! Constructive decisions are local to the finite examples. They unfold
only the already defined protocol predicates, reuse `activeDecidable`, and do
not change the models, accepted inputs, statements or any execution budget. -/
local instance boundaryUseValidDecidable (use : BoundaryUse) (size : Nat) :
    Decidable (use.Valid size) := by
  unfold BoundaryUse.Valid
  infer_instance

local instance specialPatternDecidable (format : Format) (role : BoundaryRole) (values : List Nat) :
    Decidable (specialPattern format role values) := by
  unfold specialPattern
  cases format <;> infer_instance

local instance requiresDecidable (input : Input) (start length : Nat) (role : BoundaryRole) :
    Decidable (requires input start length role) := by
  unfold requires
  cases input.format with
  | none => cases decode input.encoding ((input.bytes.drop start).take length) <;> infer_instance
  | some format =>
      cases format <;> cases decode input.encoding ((input.bytes.drop start).take length) <;> infer_instance

local instance crlfUseDecidable (input : Input) (wire : Wire) (use : BoundaryUse) :
    Decidable (crlf.crlfUses input wire use) := by
  change Decidable ((wire.format = .crlfRecords ∨ wire.format = .lfRecords) ∧ active wire use)
  infer_instance

local instance httpAgentDecidable (input : Input) (start length agent : Nat) :
    Decidable (http.fromAgent input start length agent) := by
  change Decidable (input.httpAgent = some agent ∧ 0 < length ∧ start + length ≤ input.bytes.length)
  infer_instance

local instance httpInclusionDecidable (input : Input) (wire : Wire) (use : BoundaryUse)
    (direction : HTTPHeaderDirection) : Decidable (http.includedInHeaders input wire use direction) := by
  change Decidable (Event.headerIncluded input.occurrence direction wire ∈ (evaluate input).events ∧
    use.Valid wire.data.length)
  infer_instance

local instance httpUseDecidable (input : Input) (wire : Wire) (use : BoundaryUse)
    (direction : HTTPHeaderDirection) : Decidable (http.headerUses input wire use direction) := by
  change Decidable ((wire.format = .crlfRecords ∨ wire.format = .lfRecords ∨ wire.format = .headerHT) ∧ active wire use)
  infer_instance

local instance logSourceDecidable (input : Input) (start length : Nat) :
    Decidable (logging.fromExternal input start length) := by
  change Decidable (input.origin = .external ∧ 0 < length ∧ start + length ≤ input.bytes.length)
  infer_instance

local instance logWriteDecidable (input : Input) (wire : Wire) (log : Log) :
    Decidable (logging.written input wire log) := by
  change Decidable (Event.logWritten input.occurrence log wire ∈ (evaluate input).events)
  infer_instance

local instance logFormatDecidable (log : Log) (wire : Wire) (use : BoundaryUse) :
    Decidable (logging.formatUses log wire use) := by
  change Decidable (log.format = wire.format ∧ active wire use)
  infer_instance

local instance producedDecidable (input : Input) (wire : Wire) :
    Decidable (residualUse.boundary.elements.flow.produced input wire) := by
  change Decidable ((evaluate input).output = some wire)
  infer_instance

local instance specialDecidable (input : Input) (wire : Wire) :
    Decidable (residualUse.boundary.elements.special input wire) := by
  change Decidable (boundaries wire ≠ [])
  infer_instance

local instance interpretedDecidable (wire : Wire) (outcome : Option (List (List Nat))) :
    Decidable (residualUse.boundary.elements.flow.interpret wire outcome) := by
  change Decidable (outcome = meaning wire)
  infer_instance

local instance intendedDecidable (input : Input) (outcome : Option (List (List Nat))) :
    Decidable (residualUse.boundary.elements.intended input outcome) := by
  change Decidable (intended input outcome)
  unfold intended
  cases decode input.encoding input.bytes <;> infer_instance

local instance parsedBoundaryDecidable (wire : Wire) (use : BoundaryUse) :
    Decidable (use ∈ (residualUse.boundary.parse wire).boundaries) := by
  change Decidable (use ∈ boundaries wire)
  letI : BEq BoundaryUse := instBEqOfDecidableEq
  infer_instance

def input (bytes : List Nat) (format : Format) (target : Target) : Input :=
  ⟨1,bytes,.rawOctets,some format,.raw,.external,none,target,.commit⟩

def rawWire (format : Format) (bytes : List Nat) : Wire :=
  assemble format (bytes.zipIdx.map fun row => ⟨.syntax row.1,some (row.2,1)⟩)

def literalWire (format : Format) (bytes : List Nat) : Wire :=
  assemble format (bytes.zipIdx.map fun row => ⟨.literal row.1,some (row.2,1)⟩)

theorem residual_at {input : Input} {wire : Wire} {use : BoundaryUse} {start length : Nat}
    (produced : (evaluate input).output = some wire)
    (outputValid : use.Valid (tokens wire).length)
    (nonempty : 0 < length) (sourceValid : start + length ≤ input.bytes.length)
    (required : requires input start length use.role)
    (origin : sourceSpan wire use = some (start,length))
    (control : active wire use) : residualUse.ResidualAt input wire use start length :=
  ⟨produced,outputValid,nonempty,sourceValid,required,origin,control⟩

theorem crlf_at {input : Input} {wire : Wire} {use : BoundaryUse} {start length : Nat}
    (residual : residualUse.ResidualAt input wire use start length)
    (characters : crlf.HasCRLF wire use)
    (grammar : crlf.crlfUses input wire use) : ImproperCRLFNeutralization crlf input :=
  ⟨trivial,trivial,wire,use,start,length,residual,characters,grammar⟩

theorem http_at {input : Input} {wire : Wire} {use : BoundaryUse} {start length agent : Nat}
    {direction : HTTPHeaderDirection}
    (residual : residualUse.ResidualAt input wire use start length)
    (agentSource : http.fromAgent input start length agent)
    (included : http.includedInHeaders input wire use direction)
    (grammar : http.headerUses input wire use direction) : ImproperHTTPHeaderNeutralization http input :=
  ⟨trivial,trivial,agent,direction,wire,use,start,length,agentSource,included,residual,grammar⟩

theorem log_at {input : Input} {wire : Wire} {use : BoundaryUse} {start length : Nat} {log : Log}
    (external : input.origin = .external)
    (constructed : (evaluate input).output.isSome = true)
    (residual : residualUse.ResidualAt input wire use start length)
    (source : logging.fromExternal input start length)
    (written : logging.written input wire log)
    (grammar : logging.formatUses log wire use) : ImproperLogNeutralization logging input :=
  ⟨trivial,trivial,external,constructed,log,wire,use,start,length,source,written,residual,grammar⟩

def specialCodes : List Nat := [9,10,13,32,59]

/-- Every active finite grammar use contains a syntax-eligible special token.
A literal token or unrelated raw character cannot lend it active semantics. -/
theorem active_has_special {wire : Wire} {use : BoundaryUse} (control : active wire use) :
    ∃ code, code ∈ specialCodes ∧ .syntax code ∈ wireTokens wire := by
  have lift {code : Nat}
      (member : SyntaxToken.syntax code ∈ ((wireTokens wire).drop use.start).take use.length) :
      SyntaxToken.syntax code ∈ wireTokens wire := List.mem_of_mem_drop (List.mem_of_mem_take member)
  cases kind : wire.format with
  | crlfRecords =>
      have span : ((wireTokens wire).drop use.start).take use.length = [.syntax 13,.syntax 10] :=
        (show use.role = .line ∧ _ from by simpa only [active,kind] using control).2
      exact ⟨13,by decide,lift (by rw [span]; simp)⟩
  | lfRecords =>
      have span : ((wireTokens wire).drop use.start).take use.length = [.syntax 10] :=
        (show use.role = .line ∧ _ from by simpa only [active,kind] using control).2
      exact ⟨10,by decide,lift (by rw [span]; simp)⟩
  | semicolonFields =>
      have span : ((wireTokens wire).drop use.start).take use.length = [.syntax 59] :=
        (show use.role = .parameter ∧ _ from by simpa only [active,kind] using control).2
      exact ⟨59,by decide,lift (by rw [span]; simp)⟩
  | headerHT =>
      cases parsed : parseHeader (wireTokens wire) with
      | none => simp only [active,kind,parsed] at control
      | some field =>
          cases field with
          | ordinary payload => simp only [active,kind,parsed] at control
          | continued marker payload =>
              have span : ((wireTokens wire).drop use.start).take use.length = [.syntax marker.code] :=
                (show use.role = .value ∧ use.start = 2 ∧ use.length = 1 ∧ _ from
                  by simpa only [active,kind,parsed] using control).2.2.2
              cases marker with
              | tab => exact ⟨9,by decide,lift (by rw [span]; simp [ContinuationMarker.code])⟩
              | space => exact ⟨32,by decide,lift (by rw [span]; simp [ContinuationMarker.code])⟩
  | literalLFThenSemicolon =>
      have span : ((wireTokens wire).drop use.start).take use.length = [.literal 10,.syntax 59] :=
        (show use.role = .parameter ∧ _ from by simpa only [active,kind] using control).2
      exact ⟨59,by decide,lift (by rw [span]; simp)⟩
  | literalData => simp only [active,kind] at control

theorem known_output_without_special_excludes_failure (input : Input) (wire : Wire)
    (produced : (evaluate input).output = some wire)
    (safe : ∀ code, code ∈ specialCodes → SyntaxToken.syntax code ∉ wireTokens wire) :
    ¬ residualUse.Failure input := by
  rintro ⟨_,_,actual,use,start,length,residual⟩
  have same : actual = wire := Option.some.inj (residual.1.symm.trans produced)
  subst actual
  obtain ⟨code,special,member⟩ := active_has_special residual.2.2.2.2.2.2
  exact safe code special member

theorem no_agent_excludes_http (input : Input) (missing : input.httpAgent = none) :
    ¬ ImproperHTTPHeaderNeutralization http input := by
  rintro ⟨_,_,agent,_,_,_,_,_,source,_,_,_⟩
  have actual : input.httpAgent = some agent := source.1
  rw [missing] at actual
  contradiction

def crlfRecord := input [65,13,10,66] .crlfRecords .constructOnly
def crlfRecordWire := rawWire .crlfRecords [65,13,10,66]

theorem crlf_input_is_unneutralized : ImproperCRLFNeutralization crlf crlfRecord :=
  crlf_at (residual_at (wire := crlfRecordWire) (use := ⟨.line,1,2⟩) (start := 1) (length := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

def lfRecord := input [65,10,66] .lfRecords .constructOnly

theorem lf_only_policy_is_crlf_weakness : ImproperCRLFNeutralization crlf lfRecord :=
  crlf_at (residual_at (wire := rawWire .lfRecords [65,10,66]) (use := ⟨.line,1,1⟩)
    (start := 1) (length := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem lf_environment_is_not_http : ¬ ImproperHTTPHeaderNeutralization http lfRecord :=
  no_agent_excludes_http lfRecord rfl

def requestHeader : Input := {crlfRecord with target := .header .request,origin := .internal,httpAgent := some 7}
def responseHeader : Input := {requestHeader with target := .header .response}

theorem request_header_is_covered : ImproperHTTPHeaderNeutralization http requestHeader :=
  http_at (residual_at (wire := crlfRecordWire) (use := ⟨.line,1,2⟩) (start := 1) (length := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (agent := 7) (direction := .request) (by decide) (by decide) (by decide)

theorem response_header_is_covered : ImproperHTTPHeaderNeutralization http responseHeader :=
  http_at (residual_at (wire := crlfRecordWire) (use := ⟨.line,1,2⟩) (start := 1) (length := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (agent := 7) (direction := .response) (by decide) (by decide) (by decide)

def encodedHeader : Input := {requestHeader with
  bytes := [65,37,48,100,37,48,97,66],encoding := .selectedPercent}
def encodedHeaderWire : Wire := ⟨.crlfRecords,[
  ⟨.syntax 65,some (0,1)⟩,⟨.syntax 13,some (1,3)⟩,
  ⟨.syntax 10,some (4,3)⟩,⟨.syntax 66,some (7,1)⟩]⟩

theorem percent_is_decoded_before_header_use :
    (evaluate encodedHeader).output = some encodedHeaderWire ∧
    sourceSpan encodedHeaderWire ⟨.line,1,2⟩ = some (1,6) ∧
    ImproperHTTPHeaderNeutralization http encodedHeader :=
  ⟨by decide,by decide,
    http_at (residual_at (wire := encodedHeaderWire) (use := ⟨.line,1,2⟩) (start := 1) (length := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (agent := 7) (direction := .request) (by decide) (by decide) (by decide)⟩

def encodedButRaw : Input := {encodedHeader with encoding := .rawOctets}

theorem percent_without_decode_is_not_a_crlf_value :
    decode .rawOctets encodedButRaw.bytes ≠ decode .selectedPercent encodedButRaw.bytes ∧
    ¬ residualUse.Failure encodedButRaw := by
  have different :
      (decode .rawOctets encodedButRaw.bytes).toOption ≠
        (decode .selectedPercent encodedButRaw.bytes).toOption := by decide
  refine ⟨(fun same => different (congrArg Except.toOption same)),?_⟩
  apply known_output_without_special_excludes_failure encodedButRaw
    (rawWire .crlfRecords [65,37,48,100,37,48,97,66]) (by decide)
  intro code special
  simp [specialCodes] at special
  rcases special with rfl | rfl | rfl | rfl | rfl <;>
    simp [rawWire,assemble,wireTokens]

def continuationHeader : Input := {requestHeader with bytes := [9,65],format := some .headerHT}
def continuationWire := rawWire .headerHT [9,65]

theorem http_tab_context_is_not_restricted_to_crlf_output :
    ImproperHTTPHeaderNeutralization http continuationHeader ∧
    ¬ ImproperCRLFNeutralization crlf continuationHeader := by
  constructor
  · exact http_at (residual_at (wire := continuationWire) (use := ⟨.value,2,1⟩) (start := 0) (length := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (agent := 7) (direction := .request) (by decide) (by decide) (by decide)
  · rintro ⟨_,_,wire,use,start,length,residual,_,control⟩
    have produced : (evaluate continuationHeader).output = some continuationWire := by decide
    have same : wire = continuationWire := Option.some.inj (residual.1.symm.trans produced)
    change (wire.format = .crlfRecords ∨ wire.format = .lfRecords) ∧ active wire use at control
    simpa [same,continuationWire,rawWire,assemble] using control.1

theorem known_non_crlf_format_excludes (input : Input) (wire : Wire)
    (produced : (evaluate input).output = some wire)
    (different : wire.format ≠ .crlfRecords ∧ wire.format ≠ .lfRecords) :
    ¬ ImproperCRLFNeutralization crlf input := by
  rintro ⟨_,_,actual,use,start,length,residual,_,control⟩
  have same : actual = wire := Option.some.inj (residual.1.symm.trans produced)
  subst actual
  rcases control.1 with isCRLF | isLF
  · exact different.1 isCRLF
  · exact different.2 isLF

def interiorOWS : Input := {continuationHeader with bytes := [65,9,32,66]}
def interiorOWSWire := rawWire .headerHT [65,9,32,66]

theorem ordinary_header_ows_remains_data :
    meaning interiorOWSWire = some [[65,9,32,66]] ∧ ¬ residualUse.Failure interiorOWS := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,_,wire,use,start,length,residual⟩
  have actual : (evaluate interiorOWS).output = some interiorOWSWire := by decide
  have same : wire = interiorOWSWire := Option.some.inj (residual.1.symm.trans actual)
  have control := residual.2.2.2.2.2.2
  simpa [same,active,interiorOWSWire,rawWire,assemble,wireTokens,parseHeader] using control

def encodedTab : Input := {continuationHeader with bytes := [37,48,57,65],encoding := .selectedPercent}
def encodedTabWire : Wire := ⟨.headerHT,[
  ⟨.syntax 13,none⟩,⟨.syntax 10,none⟩,⟨.syntax 9,some (0,3)⟩,⟨.syntax 65,some (3,1)⟩]⟩

theorem encoded_tab_requires_actual_decode_and_header_context :
    sourceSpan encodedTabWire ⟨.value,2,1⟩ = some (0,3) ∧
    ImproperHTTPHeaderNeutralization http encodedTab :=
  ⟨by decide,
    http_at (residual_at (wire := encodedTabWire) (use := ⟨.value,2,1⟩) (start := 0) (length := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (agent := 7) (direction := .request) (by decide) (by decide) (by decide)⟩

def crlfLog : Input := {crlfRecord with target := .log 4}

theorem external_crlf_is_written_without_any_reader : ImproperLogNeutralization logging crlfLog :=
  log_at rfl (by decide)
    (residual_at (wire := crlfRecordWire) (use := ⟨.line,1,2⟩) (start := 1) (length := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (log := ⟨4,.crlfRecords⟩) (by decide) (by decide) (by decide)

def semicolonLog := input [65,59,66] .semicolonFields (.log 4)
def semicolonWire := rawWire .semicolonFields [65,59,66]

theorem log_special_elements_are_not_limited_to_crlf :
    ImproperLogNeutralization logging semicolonLog ∧
    ¬ ImproperCRLFNeutralization crlf semicolonLog :=
  ⟨log_at rfl (by decide)
    (residual_at (wire := semicolonWire) (use := ⟨.parameter,1,1⟩) (start := 1) (length := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (log := ⟨4,.semicolonFields⟩) (by decide) (by decide) (by decide),
   known_non_crlf_format_excludes semicolonLog semicolonWire (by decide) (by decide)⟩

def mixedLog : Input := {input [10,59] .literalLFThenSemicolon (.log 4) with neutralizer := .literalFirst}
def mixedWire : Wire := ⟨.literalLFThenSemicolon,[
  ⟨.literal 10,some (0,1)⟩,⟨.syntax 59,some (1,1)⟩]⟩

theorem literal_lf_cannot_borrow_semicolon_control_semantics :
    crlf.HasCRLF mixedWire ⟨.parameter,0,2⟩ ∧
    ImproperLogNeutralization logging mixedLog ∧
    ¬ ImproperCRLFNeutralization crlf mixedLog :=
  ⟨by decide,
   log_at rfl (by decide)
    (residual_at (wire := mixedWire) (use := ⟨.parameter,0,2⟩) (start := 0) (length := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (log := ⟨4,.literalLFThenSemicolon⟩) (by decide) (by decide) (by decide),
   known_non_crlf_format_excludes mixedLog mixedWire (by decide) (by decide)⟩

def displayOnly : Input := {crlfLog with target := .display,httpAgent := some 7}
def constructOnly : Input := {crlfLog with target := .constructOnly}

theorem constructing_or_displaying_is_not_writing_a_log :
    ¬ ImproperLogNeutralization logging constructOnly ∧
    ¬ ImproperLogNeutralization logging displayOnly := by
  constructor
  · apply no_log_write_excludes_log_failure
    intro wire log written
    have events : (evaluate constructOnly).events = [] := by decide
    change Event.logWritten constructOnly.occurrence log wire ∈ (evaluate constructOnly).events at written
    rw [events] at written
    contradiction
  · apply no_log_write_excludes_log_failure
    intro wire log written
    have events : (evaluate displayOnly).events = [.displayed 1 crlfRecordWire] := by decide
    change Event.logWritten displayOnly.occurrence log wire ∈ (evaluate displayOnly).events at written
    rw [events] at written
    simp at written

theorem http_agent_without_header_inclusion_is_not_113 :
    ¬ ImproperHTTPHeaderNeutralization http displayOnly := by
  apply no_included_header_excludes_http_header_failure
  intro wire use direction included
  have events : (evaluate displayOnly).events = [.displayed 1 crlfRecordWire] := by decide
  have member : Event.headerIncluded displayOnly.occurrence direction wire ∈ (evaluate displayOnly).events := included.1
  rw [events] at member
  simp at member

def internalLog : Input := {crlfLog with origin := .internal}

theorem internal_log_does_not_borrow_external_origin : ¬ ImproperLogNeutralization logging internalLog :=
  no_external_input_excludes_log_failure (by change Externality.internal ≠ .external; decide)

def quotedLog : Input := {crlfLog with neutralizer := .literal}

theorem correctly_neutralized_tokens_exclude_all_three :
    ¬ residualUse.Failure quotedLog ∧
    ¬ ImproperCRLFNeutralization crlf quotedLog ∧
    ¬ ImproperHTTPHeaderNeutralization http quotedLog ∧
    ¬ ImproperLogNeutralization logging quotedLog := by
  have safe : ¬ residualUse.Failure quotedLog := by
    apply known_output_without_special_excludes_failure quotedLog
      (literalWire .crlfRecords [65,13,10,66]) (by decide)
    intro code _
    simp [literalWire,assemble,wireTokens]
  exact ⟨safe,neutralized_special_elements_exclude_crlf safe,
    fun bad => safe (http_header_failure_implies_residual_special_element bad),
    fun bad => safe (log_failure_implies_residual_special_element bad)⟩

def firstOnly : Input := {input [10,10,65] .lfRecords (.log 4) with neutralizer := .literalFirst}
def firstOnlyWire : Wire := ⟨.lfRecords,[
  ⟨.literal 10,some (0,1)⟩,⟨.syntax 10,some (1,1)⟩,⟨.syntax 65,some (2,1)⟩]⟩

theorem neutralizing_only_the_first_occurrence_is_insufficient :
    ImproperCRLFNeutralization crlf firstOnly ∧ ImproperLogNeutralization logging firstOnly := by
  have residual : residualUse.ResidualAt firstOnly firstOnlyWire ⟨.line,1,1⟩ 1 1 :=
    residual_at (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨crlf_at residual (by decide) (by decide),
    log_at rfl (by decide) residual (log := ⟨4,.lfRecords⟩) (by decide) (by decide) (by decide)⟩

def dataCRLF := input [65,13,10,66] .literalData (.log 4)

theorem crlf_presence_without_control_semantics_is_not_a_weakness : ¬ residualUse.Failure dataCRLF := by
  rintro ⟨_,_,wire,use,start,length,residual⟩
  have produced : (evaluate dataCRLF).output = some (rawWire .literalData [65,13,10,66]) := by decide
  have same : wire = rawWire .literalData [65,13,10,66] := Option.some.inj (residual.1.symm.trans produced)
  have control := residual.2.2.2.2.2.2
  simpa [same,active,rawWire,assemble] using control

def ordinary := input [74,97,110,101,32,83,109,105,116,104] .crlfRecords (.log 4)
def ordinaryWire := rawWire .crlfRecords [74,97,110,101,32,83,109,105,116,104]

theorem legal_ordinary_value_is_accepted_and_written :
    (evaluate ordinary).error = none ∧
    (evaluate ordinary).events = [.logWritten 1 ⟨4,.crlfRecords⟩ ordinaryWire] ∧
    ¬ residualUse.Failure ordinary := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨_,_,wire,use,start,length,residual⟩
  have produced : (evaluate ordinary).output = some ordinaryWire := by decide
  have same : wire = ordinaryWire := Option.some.inj (residual.1.symm.trans produced)
  have control := residual.2.2.2.2.2.2
  have span : ((wireTokens ordinaryWire).drop use.start).take use.length = [.syntax 13,.syntax 10] := by
    subst wire
    exact (show use.role = .line ∧ _ from control).2
  have member : SyntaxToken.syntax 13 ∈ wireTokens ordinaryWire :=
    List.mem_of_mem_drop (List.mem_of_mem_take (by rw [span]; simp))
  simp [ordinaryWire,rawWire,assemble,wireTokens] at member

def failBefore : Input := {crlfLog with writing := .failBeforeCommit}
def failAfter : Input := {crlfLog with writing := .failAfterCommit}

theorem failed_before_commit_creates_no_log_write :
    (evaluate failBefore).error = some .writerFailure ∧
    (evaluate failBefore).events = [.failed .writerFailure] ∧
    ¬ ImproperLogNeutralization logging failBefore := by
  refine ⟨by decide,by decide,?_⟩
  apply no_log_write_excludes_log_failure
  intro wire log written
  have events : (evaluate failBefore).events = [.failed .writerFailure] := by decide
  change Event.logWritten failBefore.occurrence log wire ∈ (evaluate failBefore).events at written
  rw [events] at written
  simp at written

theorem failed_after_commit_preserves_actual_log_effect :
    (evaluate failAfter).error = some .writerFailure ∧
    (evaluate failAfter).events = [.logWritten 1 ⟨4,.crlfRecords⟩ crlfRecordWire,.failed .writerFailure] ∧
    ImproperLogNeutralization logging failAfter :=
  ⟨by decide,by decide,
   log_at rfl (by decide)
    (residual_at (wire := crlfRecordWire) (use := ⟨.line,1,2⟩) (start := 1) (length := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (log := ⟨4,.crlfRecords⟩) (by decide) (by decide) (by decide)⟩

def unknownCodec : Input := {encodedHeader with encoding := .unknown}
def unsupportedCodec : Input := {encodedHeader with encoding := .unsupported 7}
def badEscape : Input := {encodedHeader with bytes := [37,55]}
def unknownFormat : Input := {encodedHeader with format := none}
def invalidOctet : Input := {encodedHeader with encoding := .rawOctets,bytes := [256]}

theorem unknown_inputs_preserve_exact_errors_without_output :
    evaluate unknownCodec = failed .unknownEncoding ∧
    evaluate unsupportedCodec = failed .unsupportedEncoding ∧
    evaluate badEscape = failed .malformedEscape ∧
    evaluate unknownFormat = failed .unknownFormat ∧
    evaluate invalidOctet = failed .invalidOctet := ⟨by decide,by decide,by decide,by decide,by decide⟩

def priorAudit : List Audit := (perform ordinary []).2

theorem error_keeps_prior_audit_and_written_effects :
    (perform failAfter priorAudit).1 = evaluate failAfter ∧
    (perform failAfter priorAudit).2 = priorAudit ++ [⟨1,summarize (evaluate failAfter)⟩] ∧
    (perform failAfter priorAudit).2.length = 2 ∧
    summarize (evaluate failAfter) = ⟨some .writerFailure,[.logWrite,.failure .writerFailure]⟩ :=
  ⟨rfl,rfl,by decide,by decide⟩

theorem source_span_cannot_borrow_template_crlf :
    sourceSpan continuationWire ⟨.line,0,2⟩ = none ∧
    sourceSpan continuationWire ⟨.value,2,1⟩ = some (0,1) := ⟨by decide,by decide⟩

theorem finite_parser_change_is_additional_evidence :
    boundaryModel.Failure .line crlfRecord := by
  apply residual_with_parser_change_implies_syntax_failure
    (m := residualUse) (wire := crlfRecordWire) (use := ⟨.line,1,2⟩) (start := 1) (length := 2)
  · trivial
  · trivial
  · exact residual_at (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · decide

def spaceHeader : Input := {continuationHeader with bytes := [32,65]}

theorem leading_space_uses_the_same_continuation_grammar :
    ImproperHTTPHeaderNeutralization http spaceHeader :=
  http_at (residual_at (wire := rawWire .headerHT [32,65]) (use := ⟨.value,2,1⟩) (start := 0) (length := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (agent := 7) (direction := .request) (by decide) (by decide) (by decide)

theorem malformed_header_context_has_no_fabricated_interpretation :
    parseHeader [.syntax 65,.syntax 9] = none := rfl

theorem another_occurrence_direction_or_output_cannot_supply_an_event :
    Event.headerIncluded 2 .request crlfRecordWire ∉ (evaluate requestHeader).events ∧
    Event.headerIncluded 1 .response crlfRecordWire ∉ (evaluate requestHeader).events ∧
    Event.logWritten 1 ⟨4,.lfRecords⟩ firstOnlyWire ∉ (evaluate crlfLog).events ∧
    sourceSpan encodedHeaderWire ⟨.line,1,2⟩ ≠ some (1,2) :=
  ⟨by decide,by decide,by decide,by decide⟩

/-- An unavailable optional parser does not erase same-flow neutralization
failure. This contract boundary leaves the original executable protocol intact. -/
def withoutParser : CRLFNeutralization Input Wire (List (List Nat)) Nat :=
  {crlf with use := {residualUse with boundary := {boundaryModel with parse := fun _ => ⟨none,[]⟩}}}

theorem unavailable_parser_does_not_erase_unneutralized_crlf :
    ImproperCRLFNeutralization withoutParser crlfRecord ∧
    (withoutParser.use.boundary.parse crlfRecordWire).outcome = none :=
  ⟨crlf_input_is_unneutralized,rfl⟩

end CWE.LineHeaderLogExamples
