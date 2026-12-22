import TwoP3Formal.NormalizedLocalExtension
import TwoP3Formal.ComponentExtensionTransport
import TwoP3Formal.StructuralClassification

/-! Closed proofs of the manuscript's structural and main theorems. -/
namespace TwoP3
open SimpleGraph
namespace HeptagramBagSystem
variable {V : Type*} [Finite V] {G : SimpleGraph V}

theorem component_core_coloring_extension (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {q : ℕ} (g : H.FixedCoreColoring q) (c : OutsideComponent G H.coloringCore)
    (hV : ∃t,H.OccursIn (outsidePart G H.coloringCore c) t)
    (hc : (G.induce (componentClosedSet G H.coloringCore c)).Colorable q) :
    H.CoreBoundaryExtends g c := by
  apply H.component_extension_of_normalized hG hT hmax g c hV hc
  intro H' hmax' g' c' hshape hc'
  obtain ⟨two,hactive,hsupp⟩ := hshape.local_shape
  exact H'.normalized_local_coloring_extension hG hT hmax'
    (outsidePart G H'.coloringCore c')
    (outsidePart_closedConnectedRegion H'.coloringCore c')
    two (fun t => (hactive t).symm) hsupp
    (outsidePart_neighbors_subset_core H'.coloringCore c') g' hc'

end HeptagramBagSystem

/-- Manuscript Lemma 6.1 with all attachment and coloring dependencies supplied. -/
theorem heptagram_attachment_cutset : HeptagramAttachmentCutset := by
  intro F hG hT H hmax d
  refine ⟨H.compliantSeparation_of_fixedCore_extensions F hG hT hmax d ?_⟩
  intro q g c hV hc
  exact H.component_core_coloring_extension hG hT hmax g c hV hc

/-- Actual basic core joined to a complete multipartite factor with omega-3 parts. -/
theorem theorem14 : Theorem14 :=
  theorem14_of_heptagram_attachment heptagram_attachment_cutset

/-- Theorem 1.3 with the explicitly accepted external SPGT result. -/
theorem theorem13 : Theorem13 :=
  theorem13_of_structure (structuralInput_of_theorem14 theorem14)

end TwoP3
