namespace SourceModuleDependencies

open CWE.ModuleDependencyManifest

/-- The single reference points outside the complete declared module list. -/
def manifest : Manifest Bool := ⟨[false], [(false, true)]⟩

end SourceModuleDependencies
