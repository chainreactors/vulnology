namespace SourceModuleDependencies

open CWE.ModuleDependencyManifest

/-- This fixture is the complete module inventory and directed reference list. -/
def manifest : Manifest Bool := ⟨[false, true], [(false, true), (true, false)]⟩

end SourceModuleDependencies
