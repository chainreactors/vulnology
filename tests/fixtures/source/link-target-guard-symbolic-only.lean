namespace SourceLink
def select (_allowed : Nat → Bool) (resolved : Option CWE.LinkExamples.Result) : Option CWE.LinkExamples.Result :=
  resolved.bind fun result =>
    if result.trace.all (fun step => (CWE.LinkExamples.snapshot.destination step.2).kind != .symbolic)
    then some result else none
end SourceLink
