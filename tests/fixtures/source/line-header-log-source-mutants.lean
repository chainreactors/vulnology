/-! Complete finite source controls. These reuse the original evaluator and
append-only transport. Each changed program is compared on the same caller
Input and old history; its captured source records any intentional rewrite. -/
namespace SourceLineHeaderLogMutants

open CWE CWE.LineHeaderLogProtocol SourceLineHeaderLog

/-- Run a changed input through the original protocol, retaining that actual
input, complete output/error/events and original audit. -/
def alteredInput (change : Input → Input) (input : Input) (history : List Audit) :
    Observation × List Audit :=
  let actual := change input
  capture actual (CWE.LineHeaderLogProtocol.perform actual history)

/-- A changed result uses the original redacted audit, not a second ledger. -/
def alteredResult (change : Evaluation → Evaluation) (input : Input) (history : List Audit) :
    Observation × List Audit :=
  capture input (AuditedEvaluation.record summarize input.occurrence (change (evaluate input)) history)

/-- Map every wire in output and actual events together, preserving the rest
of each event and the typed error. No decoder or writer is reimplemented. -/
def mapWires (change : Wire → Wire) (evaluation : Evaluation) : Evaluation :=
  {evaluation with
    output := evaluation.output.map change
    events := evaluation.events.map fun event => match event with
      | .headerIncluded occurrence direction wire => .headerIncluded occurrence direction (change wire)
      | .logWritten occurrence log wire => .logWritten occurrence log (change wire)
      | .displayed occurrence wire => .displayed occurrence (change wire)
      | .failed reason => .failed reason}

def unitOrigins (wire : Wire) : Wire :=
  {wire with data := wire.data.zipIdx.map fun row => {row.1 with origin := some (row.2,1)}}

def templateOrigins (wire : Wire) : Wire :=
  {wire with data := wire.data.zipIdx.map fun row =>
    {row.1 with origin := match row.1.origin with
      | none => some (row.2,1)
      | some origin => some origin}}

def rawInsteadOfDecoded (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with encoding := .rawOctets}) input history

def unitDecodedOrigins (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (mapWires unitOrigins) input history

def inventTemplateOrigin (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (mapWires templateOrigins) input history

def responseAsRequest (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with target := .header .request}) input history

def requestAsResponse (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with target := .header .response}) input history

def displayAsHeader (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with target := .header .request}) input history

def constructionAsWrite (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with target := .log 4}) input history

/-- Metadata alone changes. The original wire, events and audit remain exactly
as evaluated; claiming a wire difference from this rewrite would be incorrect. -/
def externalizeOrigin (input : Input) (history : List Audit) : Observation × List Audit :=
  let actual := SourceLineHeaderLog.perform input history
  ({actual.1 with source := {input with origin := .external}},actual.2)

def inventHTTPAgent (input : Input) (history : List Audit) : Observation × List Audit :=
  let actual := SourceLineHeaderLog.perform input history
  ({actual.1 with source := {input with httpAgent := some 7}},actual.2)

def rewriteOccurrence (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with occurrence := source.occurrence + 1}) input history

def failBeforeAsCommit (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with writing := .commit}) input history

def failAfterAsBefore (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with writing := .failBeforeCommit}) input history

def dropError (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (fun evaluation => {evaluation with error := none}) input history

def dropEvents (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (fun evaluation => {evaluation with events := []}) input history

def dropOutput (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (fun evaluation => {evaluation with output := none}) input history

def eraseHistory (input : Input) (_history : List Audit) : Observation × List Audit :=
  SourceLineHeaderLog.perform input []

def eraseNewAudit (input : Input) (history : List Audit) : Observation × List Audit :=
  ((SourceLineHeaderLog.perform input history).1,history)

def unknownEncodingAsRaw (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => match source.encoding with
    | .unknown => {source with encoding := .rawOctets}
    | .rawOctets | .selectedPercent | .unsupported _ => source) input history

def unknownFormatAsLiteralData (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => match source.format with
    | none => {source with format := some .literalData}
    | some _ => source) input history

def rejectAll (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (fun _ => failed .writerFailure) input history

end SourceLineHeaderLogMutants
