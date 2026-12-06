namespace SourceLink
def select (allowed : Nat → Bool) (resolved : Option CWE.LinkExamples.Result) : Option CWE.LinkExamples.Result :=
  resolved.bind (DataTransform.transformThenValidate id (fun result => allowed result.target = true))
end SourceLink
