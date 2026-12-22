import TwoP3Formal.Forbidden
import TwoP3Formal.StructuralConsequences

/-!
# Exact target and modular final deduction of Theorem 1.3

This module separates the coloring induction from the structural arguments.
The two inputs are supplied in `FinalTheorems.lean`: the structural theorem
is proved in this project, and SPGT is the explicitly accepted external result.
`TwoP3.theorem13` is the closed main theorem with no structural input parameter.
-/

namespace TwoP3

/-- The chromatic consequence of the strong perfect graph theorem needed here.
The accepted external instance is declared in `AcceptedSPGT.lean`. -/
def StrongPerfectGraphInput : Prop :=
  ∀ G : FinGraph, OddHoleFree G.graph → OddHoleFree G.graphᶜ → G.chi = G.omega

/-- The structural consequence used in the final induction.
The stronger full classification is proved as `TwoP3.theorem14` in
`FinalTheorems.lean` and supplies this actual join certificate. -/
def StructuralInput : Prop :=
  ∀ G : FinGraph, Admissible G.graph → Nonempty (antiC7 ↪g G.graph) →
    ¬Nonempty (CompliantSeparation G) → Nonempty (CoreJoinCertificate G)

/-- The exact main result, including the `omega ≥ 3` guard in its equality case.
This declaration defines the target proposition; it does not prove it. -/
def Theorem13 : Prop :=
  ∀ G : FinGraph, Admissible G.graph → MainConclusion G

/-- Checked final deduction, conditional on the two explicitly displayed inputs.
This theorem must not be described as an unconditional proof of `Theorem13`. -/
theorem theorem13_of_inputs
    (hperfect : StrongPerfectGraphInput) (hstructure : StructuralInput) :
    Theorem13 := by
  classical
  have hroot : ∀ G : FinGraph, Admissible G.graph →
      G.chi ≤ G.omega ∨
      (G.chi ≤ G.omega + 1 ∧ ExtremalWitness G G.omega) ∨
        Nonempty (FinGraph.Split G) := by
    intro G hG
    by_cases hsep : Nonempty (CompliantSeparation G)
    · exact Or.inr (Or.inr (CompliantSeparation.nonempty_split hsep))
    · by_cases hseven : Nonempty (antiC7 ↪g G.graph)
      · obtain ⟨s⟩ := hstructure G hG hseven hsep
        exact Or.inr (Or.inl ⟨s.mainConclusion.1, s.extremalWitness⟩)
      · exact Or.inl (le_of_eq
          (hperfect G hG.2 (hG.compl_oddHoleFree_of_no_antiC7 hseven)))
  exact FinGraph.bound_and_equality_of_root_cases
    (fun G => Admissible G.graph) ExtremalWitness
    (fun e hG => hG.of_embedding e)
    (fun e h => extremalWitness_mono e h)
    (fun G h => extremalWitness_chromatic_lower_bound G G.omega h)
    hroot

end TwoP3
