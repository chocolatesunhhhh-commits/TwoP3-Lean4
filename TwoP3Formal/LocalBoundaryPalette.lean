import TwoP3Formal.LocalBoundarySets
import TwoP3Formal.CoreBoundaryColoring

/-! Palette witnesses and ordering for the fixed global core coloring. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

namespace FixedCoreColoring
variable {q : ℕ}

def AgreesOnLocalBase (g : H.FixedCoreColoring q) (D L : Set V)
    (hLN : L ⊆ externalNeighborhood G D)
    (hN : externalNeighborhood G D ⊆ H.coloringCore)
    (f : (G.induce (localComponentPiece G D)).Coloring (Fin q)) : Prop :=
  ∀v : localComponentPiece G D, ∀hv : v.val∈H.localBaseBoundary D L,
    f v = g.coloring ⟨v.val,hN (H.localBaseBoundary_sub_neighborhood D L hLN hv)⟩

end FixedCoreColoring

theorem LocalBoundaryGeometry.target_witness {D L : Set V} {two : Bool}
    (geo : H.LocalBoundaryGeometry D two) (hDW : D ⊆ H.carrierᶜ)
    (hLN : L ⊆ externalNeighborhood G D)
    (hN : externalNeighborhood G D ⊆ H.coloringCore)
    {q : ℕ} (g : H.FixedCoreColoring q)
    (f : (G.induce (localComponentPiece G D)).Coloring (Fin q))
    (hfix : g.AgreesOnLocalBase D L hLN hN f)
    (t : Fin 7) (ht : LocalActiveType two t) :
    ∃a : localComponentPiece G D,
      a.val∈H.localOppositeBoundary D t ∧ f a=g.bagColor t := by
  obtain ⟨v,hvD,hv⟩ := (geo.occurs t).mp ht
  obtain ⟨u,p,hp⟩ := hv
  rcases g.occurring_opposite t ⟨v,u,p,hp⟩ with he | he
  · obtain ⟨a,ha,hva⟩ := hp.first_minus
    have haN : a.val∈externalNeighborhood G D :=
      ⟨fun haD => hDW haD a.property,v,hvD,hva.symm⟩
    have haP : a.val∈boundaryCorePart (G := G) H.bag D (t-3) :=
      ⟨a.property,haN,ha⟩
    have haA : a.val∈H.localOppositeBoundary D t := Or.inl haP
    refine ⟨⟨a,Or.inr haN⟩,haA,?_⟩
    exact (hfix ⟨a,Or.inr haN⟩ (H.localOppositeBoundary_sub_base D L ht haA)).trans
      ((g.boundary_part_color haP (hN haN)).trans he.symm)
  · obtain ⟨a,ha,hva⟩ := hp.first_plus
    have haN : a.val∈externalNeighborhood G D :=
      ⟨fun haD => hDW haD a.property,v,hvD,hva.symm⟩
    have haP : a.val∈boundaryCorePart (G := G) H.bag D (t+3) :=
      ⟨a.property,haN,ha⟩
    have haA : a.val∈H.localOppositeBoundary D t := Or.inr haP
    refine ⟨⟨a,Or.inr haN⟩,haA,?_⟩
    exact (hfix ⟨a,Or.inr haN⟩ (H.localOppositeBoundary_sub_base D L ht haA)).trans
      ((g.boundary_part_color haP (hN haN)).trans he.symm)

theorem LocalBoundaryGeometry.base_avoids_target {D L : Set V} {two : Bool}
    (geo : H.LocalBoundaryGeometry D two) (hDW : D ⊆ H.carrierᶜ)
    (hLN : L ⊆ externalNeighborhood G D)
    (hLK : ∀v∈L,H.IsCompleteVertex v)
    (hN : externalNeighborhood G D ⊆ H.coloringCore)
    {q : ℕ} (g : H.FixedCoreColoring q)
    (f : (G.induce (localComponentPiece G D)).Coloring (Fin q))
    (hfix : g.AgreesOnLocalBase D L hLN hN f)
    (t : Fin 7) (ht : LocalActiveType two t) :
    ∀y : localComponentPiece G D, y.val∈H.localBaseBoundary D L →
      y.val∉H.localOppositeBoundary D t → f y≠g.bagColor t := by
  obtain ⟨a,ha,haf⟩ := geo.target_witness hDW hLN hN g f hfix t ht
  intro y hy hyn he
  exact f.valid (v := a) (w := y)
    (geo.opposite_complete_base_rest L hLK ht ha hy hyn) (haf.trans he.symm)

theorem LocalBoundaryGeometry.starting_order {D L : Set V}
    (geo : H.LocalBoundaryGeometry D true) (hDW : D ⊆ H.carrierᶜ)
    (hLN : L ⊆ externalNeighborhood G D)
    (_hLK : ∀v∈L,H.IsCompleteVertex v)
    (hN : externalNeighborhood G D ⊆ H.coloringCore)
    {q : ℕ} (g : H.FixedCoreColoring q)
    (f : (G.induce (localComponentPiece G D)).Coloring (Fin q))
    (hfix : g.AgreesOnLocalBase D L hLN hN f) :
    (∀v : localComponentPiece G D,
      v.val∈boundaryCorePart (G := G) H.bag D 5 → f v≠g.bagColor 4) ∨
    (∀v : localComponentPiece G D,
      v.val∈boundaryCorePart (G := G) H.bag D 4 → f v≠g.bagColor 5) := by
  have h4 : LocalActiveType true 4 := Or.inl rfl
  have h5 : LocalActiveType true 5 := Or.inr ⟨rfl,rfl⟩
  obtain ⟨v4,hv4D,hv4⟩ := (geo.occurs 4).mp h4
  obtain ⟨v5,hv5D,hv5⟩ := (geo.occurs 5).mp h5
  have hc4 : g.bagColor 4=g.bagColor 0 ∨ g.bagColor 4=g.bagColor 1 := by
    rcases g.occurring_opposite 4 ⟨v4,hv4⟩ with he | he
    · exact Or.inr he
    · exact Or.inl he
  have hc5 : g.bagColor 5=g.bagColor 1 ∨ g.bagColor 5=g.bagColor 2 := by
    rcases g.occurring_opposite 5 ⟨v5,hv5⟩ with he | he
    · exact Or.inr he
    · exact Or.inl he
  obtain ⟨u4,p4,hp4⟩ := hv4
  obtain ⟨u5,p5,hp5⟩ := hv5
  obtain ⟨a,ha,hv4a⟩ := hp4.first_plus
  obtain ⟨b,hb,hv5b⟩ := hp5.first_minus
  have ha0 : H.bag a=0 := ha
  have hb2 : H.bag b=2 := hb
  have haN : a.val∈externalNeighborhood G D :=
    ⟨fun haD => hDW haD a.property,v4,hv4D,hv4a.symm⟩
  have hbN : b.val∈externalNeighborhood G D :=
    ⟨fun hbD => hDW hbD b.property,v5,hv5D,hv5b.symm⟩
  have haP : a.val∈boundaryCorePart (G := G) H.bag D 0 := ⟨a.property,haN,ha0⟩
  have hbP : b.val∈boundaryCorePart (G := G) H.bag D 2 := ⟨b.property,hbN,hb2⟩
  let aa : localComponentPiece G D := ⟨a,Or.inr haN⟩
  let bb : localComponentPiece G D := ⟨b,Or.inr hbN⟩
  have haf : f aa=g.bagColor 0 :=
    (hfix aa (H.localOppositeBoundary_sub_base D L h4 (Or.inr haP))).trans
      (g.boundary_part_color haP (hN haN))
  have hbf : f bb=g.bagColor 2 :=
    (hfix bb (H.localOppositeBoundary_sub_base D L h5 (Or.inl hbP))).trans
      (g.boundary_part_color hbP (hN hbN))
  have h50 : ∀v : localComponentPiece G D,
      v.val∈boundaryCorePart (G := G) H.bag D 5 → f v≠g.bagColor 0 := by
    intro v hv he
    obtain ⟨hvW,hvN,hv5⟩ := hv
    have hvD := H.boundaryCorePart_neighbor ⟨hvW,hvN,hv5⟩
    have hva : G.Adj v.val a := geo.central_complete 5 h5 ⟨v,hvW⟩ hv5 hvD a
      (Or.inr (Or.inr (Or.inr ha0)))
    exact f.valid (v := v) (w := aa) hva (he.trans haf.symm)
  have h42 : ∀v : localComponentPiece G D,
      v.val∈boundaryCorePart (G := G) H.bag D 4 → f v≠g.bagColor 2 := by
    intro v hv he
    obtain ⟨hvW,hvN,hv4⟩ := hv
    have hvD := H.boundaryCorePart_neighbor ⟨hvW,hvN,hv4⟩
    have hvb : G.Adj v.val b := geo.central_complete 4 h4 ⟨v,hvW⟩ hv4 hvD b (Or.inl hb2)
    exact f.valid (v := v) (w := bb) hvb (he.trans hbf.symm)
  exact two_type_starting_order f
    (Subtype.val ⁻¹' boundaryCorePart (G := G) H.bag D 4)
    (Subtype.val ⁻¹' boundaryCorePart (G := G) H.bag D 5)
    (g.bagColor 0) (g.bagColor 1) (g.bagColor 2) (g.bagColor 4) (g.bagColor 5)
    hc4 hc5 (g.consecutive_distinct 4).1 h50 h42

end HeptagramBagSystem
end TwoP3
