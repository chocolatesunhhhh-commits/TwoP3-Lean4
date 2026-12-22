import TwoP3Formal.Main

/-! Theorem 1.1 states the chromatic consequence of the Strong Perfect Graph
Theorem used here. This is the only additional mathematical axiom.
The structural classification is proved independently. -/
namespace TwoP3

axiom accepted_strongPerfectGraph : StrongPerfectGraphInput

/-- Relative to the accepted external theorem, only the manuscript's structural
input remains to be supplied. -/
theorem theorem13_of_structure (hstructure : StructuralInput) : Theorem13 :=
  theorem13_of_inputs accepted_strongPerfectGraph hstructure

end TwoP3
