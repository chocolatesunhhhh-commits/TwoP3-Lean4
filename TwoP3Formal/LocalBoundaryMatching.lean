import TwoP3Formal.LocalBoundaryParts
import TwoP3Formal.CoreBoundaryColoring

/-! Match the actual harmonious local boundary to the one fixed core coloring. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable (H : HeptagramBagSystem G)

theorem localBoundaryParts_sub_neighborhood (D L : Set V)
    (P : MultipartitePresentation (G.induce L))
    (hLN : L ⊆ externalNeighborhood G D) :
    ∀ i, H.localBoundaryParts D L P i ⊆ externalNeighborhood G D := by
  intro i v hv
  cases i with
  | inl i => exact hv.choose_spec.1
  | inr i => exact hLN hv.choose

namespace FixedCoreColoring
variable {H} {q : ℕ}

theorem equal_on_local_part (c : FixedCoreColoring H q)
    (D L : Set V) (P : MultipartitePresentation (G.induce L))
    (hLK : ∀v∈L,H.IsCompleteVertex v)
    (i : Fin 3 ⊕ Fin P.parts) {u v : V}
    (hu : u ∈ H.localBoundaryParts D L P i)
    (hv : v ∈ H.localBoundaryParts D L P i)
    (huC : u ∈ H.coloringCore) (hvC : v ∈ H.coloringCore) :
    c.coloring ⟨u,huC⟩ = c.coloring ⟨v,hvC⟩ := by
  cases i with
  | inl i =>
    obtain ⟨huW,huN,hui⟩ := hu
    obtain ⟨hvW,hvN,hvi⟩ := hv
    change c.coloring ⟨u,Or.inl huW⟩ = c.coloring ⟨v,Or.inl hvW⟩
    rw [c.on_core ⟨u,huW⟩,c.on_core ⟨v,hvW⟩,hui,hvi]
  | inr i =>
    exact c.equal_on_nonadjacent_complete (hLK u hu.choose) (hLK v hv.choose)
      (P.ambientParts_stable i hu hv)

/-- The initial local coloring agrees with the fixed global coloring on
all small boundary bags and every multipartite boundary class. -/
theorem exists_local_coloring_agree [Finite V] (c : FixedCoreColoring H q)
    (D L : Set V) (P : MultipartitePresentation (G.induce L))
    (hN : externalNeighborhood G D ⊆ H.coloringCore)
    (hLN : L ⊆ externalNeighborhood G D)
    (hLK : ∀v∈L,H.IsCompleteVertex v)
    (hHarm : HarmoniousPartition (G.induce (localComponentPiece G D))
      (inducedParts (nonemptyParts (H.localBoundaryParts D L P))
        (localComponentPiece G D)))
    (hc : (G.induce (localComponentPiece G D)).Colorable q) :
    ∃ f : (G.induce (localComponentPiece G D)).Coloring (Fin q),
      ∀i v (hv : v ∈ H.localBoundaryParts D L P i),
        f ⟨v,H.localBoundaryParts_sub_piece D L P hLN i hv⟩ =
        c.coloring ⟨v,hN (H.localBoundaryParts_sub_neighborhood D L P hLN i hv)⟩ := by
  classical
  let A := localComponentPiece G D
  let U : Set A := {v | v.val ∈ H.coloringCore}
  have hXU : ∀i, inducedParts (nonemptyParts (H.localBoundaryParts D L P)) A i ⊆ U := by
    intro i v hv
    exact hN (H.localBoundaryParts_sub_neighborhood D L P hLN i.val hv)
  let target : ((G.induce A).induce U).Coloring (Fin q) := by
    refine Coloring.mk (fun v => c.coloring ⟨v.val.val,v.property⟩) ?_
    intro u v huv he
    exact c.coloring.valid (v := ⟨u.val.val,u.property⟩)
      (w := ⟨v.val.val,v.property⟩) huv he
  have hmono : ∀i u v
      (hu : u ∈ inducedParts (nonemptyParts (H.localBoundaryParts D L P)) A i)
      (hv : v ∈ inducedParts (nonemptyParts (H.localBoundaryParts D L P)) A i),
      target ⟨u,hXU i hu⟩ = target ⟨v,hXU i hv⟩ := by
    intro i u v hu hv
    exact c.equal_on_local_part D L P hLK i.val hu hv _ _
  obtain ⟨c₀⟩ := hc
  obtain ⟨f,hf⟩ := hHarm.exists_coloring_agree U hXU target hmono c₀
  refine ⟨f,?_⟩
  intro i v hv
  let j : NonemptyPartIndex (H.localBoundaryParts D L P) := ⟨i,v,hv⟩
  exact hf j ⟨v,H.localBoundaryParts_sub_piece D L P hLN i hv⟩ hv

end FixedCoreColoring
end HeptagramBagSystem
end TwoP3
