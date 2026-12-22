import TwoP3Formal.NormalizedRecoloring
import TwoP3Formal.LocalBoundaryGeometryConstruction
import TwoP3Formal.LocalBoundaryHarmonious
import TwoP3Formal.LocalBoundaryMatching

/-! The unconditional normalized local coloring-extension theorem. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

/-- The fixed coloring of the whole heptagram core extends over an actual
normalized outside component with every boundary color preserved. -/
theorem normalized_local_coloring_extension [Finite V] (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : ClosedConnectedRegion G H.coloringCore D)
    (two : Bool) (hactive : ∀ t, H.OccursIn D t ↔ LocalActiveType two t)
    (hsupp : ∀ w : H.carrier, (∃ x ∈ D, G.Adj x w) →
      NormalizedBoundarySupport two (H.bag w))
    (hN : externalNeighborhood G D ⊆ H.coloringCore)
    {q : ℕ} (g : FixedCoreColoring H q)
    (hc : (G.induce (localComponentPiece G D)).Colorable q) :
    ∃ f : (G.induce (localComponentPiece G D)).Coloring (Fin q),
      ∀ v (hv : v ∈ externalNeighborhood G D),
        f ⟨v,Or.inr hv⟩ = g.coloring ⟨v,hN hv⟩ := by
  classical
  let L := externalNeighborhood G D ∩ H.completeVertexSet
  have hLN : L ⊆ externalNeighborhood G D := fun _ h => h.1
  have hLK : ∀ v ∈ L, H.IsCompleteVertex v := fun _ h => h.2
  have hNWL : externalNeighborhood G D ⊆ H.carrier ∪ L := by
    intro v hv
    rcases hN hv with hw | hk
    · exact Or.inl hw
    · exact Or.inr ⟨hv,hk⟩
  let P : MultipartitePresentation (G.induce L) :=
    multipartite_of_complete_to_antiC7 hG.1
      ((SimpleGraph.Embedding.induce H.carrier).comp H.axioms.antiC7Embedding) L
      (fun v hv i => hLK v hv (H.axioms.antiC7Embedding i))
  have hDW : D ⊆ H.carrierᶜ := fun _ hv hw => hD.outside hv (Or.inl hw)
  have geo := localBoundaryGeometry_of_shape hG hT hmax D hD two
    (fun t => (hactive t).symm) hsupp
  have hHarm := geo.harmonious hG.2 hDW L P hLN hLK hNWL
  obtain ⟨f₀,hf₀⟩ := g.exists_local_coloring_agree D L P hN hLN hLK hHarm hc
  have hfix : g.AgreesOnLocalBase D L hLN hN f₀ := by
    intro v hv
    have hv' : v.val ∈ ⋃ i, H.localBoundaryParts D L P i := by
      rwa [H.localBoundaryParts_union D L P]
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hv'
    exact hf₀ i v.val hi
  exact geo.recolor_fixed_core hG.2 hDW hLN hLK hN hNWL g f₀ hfix

end HeptagramBagSystem
end TwoP3
