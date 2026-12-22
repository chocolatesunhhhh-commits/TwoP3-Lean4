import TwoP3Formal.LocalBoundaryRawParity

/-! The concrete harmonious partition of Z0 inside the component piece. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- The nonempty small core fibers and the multipartite classes in `L`
form an actual harmonious partition in the induced component piece. -/
theorem LocalBoundaryGeometry.harmonious {D : Set V} {two : Bool}
    (h : H.LocalBoundaryGeometry D two) (hG : OddHoleFree G)
    (hDW : D ⊆ H.carrierᶜ) (L : Set V) (P : MultipartitePresentation (G.induce L))
    (hLN : L ⊆ externalNeighborhood G D)
    (hLK : ∀ v ∈ L, H.IsCompleteVertex v)
    (hN : externalNeighborhood G D ⊆ H.carrier ∪ L) :
    HarmoniousPartition (G.induce (localComponentPiece G D))
      (inducedParts (nonemptyParts (H.localBoundaryParts D L P)) (localComponentPiece G D)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨v, hv⟩ := i.property
    exact ⟨⟨v, H.localBoundaryParts_sub_piece D L P hLN i.val hv⟩, hv⟩
  · intro i j hij u v hu hv
    exact H.localBoundaryParts_complete D L P hLK h.small_complete
      (fun he => hij (Subtype.ext he)) hu hv
  · intro i a b ha hb p hp hout
    let q := p.map (SimpleGraph.Embedding.induce (localComponentPiece G D)).toHom
    have hq : InducedWalk q := hp.map (SimpleGraph.Embedding.induce (localComponentPiece G D))
    have hqout : InteriorOutside q (⋃ j, H.localBoundaryParts D L P j) := by
      intro k hk0 hkl hmem
      have hm : q.getVert k ∈ ⋃ j, nonemptyParts (H.localBoundaryParts D L P) j := by
        rwa [nonemptyParts_union]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
      apply hout k hk0 (by simpa [q] using hkl)
      exact Set.mem_iUnion.mpr ⟨j, by simpa [q, inducedParts] using hj⟩
    have hqDC : InteriorIn q (D ∪ H.localCentralBoundary D two) := by
      intro k hk0 hkl
      apply H.localBoundary_cover D L P two hN h.support (q.getVert k)
      · simpa [q] using (p.getVert k).property
      · exact hqout k hk0 hkl
    have he := even_path_of_central_extensions
      (h.raw_part_paths_even hG hDW L P hLK i.val ha hb)
      (h.raw_part_central_extensions L P hLK i.val ha hb) q hq hqDC
    simpa [q] using he

end HeptagramBagSystem
end TwoP3
