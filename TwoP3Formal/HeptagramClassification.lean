import TwoP3Formal.HeptagramUniversal
import TwoP3Formal.HeptagramSix
import TwoP3Formal.HeptagramFive
import TwoP3Formal.HeptagramFour

/-! # The single-vertex attachment classification

This combines the complete Appendix A.1 case analysis.  The only maximality
input is that the external vertex cannot be inserted into one of the seven
bags.  The ambient maximal-heptagram condition implies this input.
-/

namespace TwoP3
open SimpleGraph
namespace FullHeptagram
variable {V : Type*} {G : SimpleGraph V} {b : V → Fin 7} {N : V → Prop}

/-- The manuscript single-vertex lemma (label `6.1`): a vertex outside a maximal heptagram
is universal on its core, is a Y-vertex with all the defining completeness
conditions, or meets only three consecutive bags with pairwise complete
neighbor parts.  The core bags may have arbitrary cardinalities. -/
theorem single_vertex_classification (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hT : ¬Nonempty (T11 ↪g VertexExtension G N))
    (hmax : ∀k : Fin 7, ¬FullHeptagram (VertexExtension G N) (fun x => x.elim k b)) :
    (∀v,N v) ∨
      (∃t,IsYAttachment G b N t) ∨
      (∃t,(∀v,N v → ThreeConsecutive t (b v)) ∧
        ∀u v,N u → N v → b u≠b v → G.Adj u v) := by
  classical
  have hbound : (occupiedIndices b N).card ≤ 7 := by
    simpa using (occupiedIndices b N).card_le_univ
  by_cases hseven : (occupiedIndices b N).card=7
  · left
    apply h.all_bags_occupied_universal hG
    have hall : occupiedIndices b N = Finset.univ :=
      (occupiedIndices b N).eq_univ_of_card (by simpa using hseven)
    intro i
    have hi : i ∈ occupiedIndices b N := by rw [hall]; exact Finset.mem_univ i
    simpa [occupiedIndices] using hi
  · right
    have h6 := h.occupied_count_ne_six hG
    have h5 := h.occupied_count_ne_five hG hT
    have h4 := h.occupied_count_ne_four hG hmax
    exact h.attachment_of_at_most_three hG.2 (by omega)

end FullHeptagram
end TwoP3
