import TwoP3Formal.BasicGraphs
import TwoP3Formal.Join
import TwoP3Formal.Framework

/-! The extremal induced graph in Theorem 1.3 and its unconditional lower bound. -/
namespace TwoP3

/-- The induced graph `complement(C7) join K_m`. -/
def extremalGraph (m : ℕ) : SimpleGraph (Fin 7 ⊕ Fin m) :=
  join antiC7 (⊤ : SimpleGraph (Fin m))

theorem extremalGraph_chromaticNumber (m : ℕ) :
    (extremalGraph m).chromaticNumber = (4 + m : ℕ) := by
  simp [extremalGraph, antiC7_chromatic_number]

theorem extremalGraph_cliqueNum (m : ℕ) :
    (extremalGraph m).cliqueNum = 3 + m := by
  simp [extremalGraph, antiC7_clique_number]

/-- The lower guard `3 ≤ r` is essential: natural subtraction alone would
silently interpret a negative clique order as zero. -/
def ExtremalWitness (G : FinGraph) (r : ℕ) : Prop :=
  3 ≤ r ∧ Nonempty (extremalGraph (r - 3) ↪g G.graph)

theorem extremalWitness_mono {H G : FinGraph} {r : ℕ}
    (e : H.graph ↪g G.graph) (h : ExtremalWitness H r) : ExtremalWitness G r := by
  obtain ⟨hr, ⟨f⟩⟩ := h
  exact ⟨hr, ⟨f.trans e⟩⟩

/-- This implication holds for every finite graph, without forbidden-subgraph
hypotheses. It is the lower-bound direction of the equality characterization. -/
theorem extremalWitness_chromatic_lower_bound (G : FinGraph) (r : ℕ)
    (h : ExtremalWitness G r) : r + 1 ≤ G.chi := by
  obtain ⟨hr, ⟨e⟩⟩ := h
  have hle := SimpleGraph.chromaticNumber_mono_of_embedding e
  rw [extremalGraph_chromaticNumber, ← G.coe_chi] at hle
  have hnat : 4 + (r - 3) ≤ G.chi := by exact_mod_cast hle
  omega

theorem equality_of_bound_and_extremalWitness (G : FinGraph)
    (hbound : G.chi ≤ G.omega + 1) (h : ExtremalWitness G G.omega) :
    G.chi = G.omega + 1 :=
  Nat.le_antisymm hbound (extremalWitness_chromatic_lower_bound G G.omega h)

/-- The precise numerical conclusion and equality characterization. -/
def MainConclusion (G : FinGraph) : Prop :=
  G.chi ≤ G.omega + 1 ∧
    (G.chi = G.omega + 1 ↔ ExtremalWitness G G.omega)

end TwoP3
