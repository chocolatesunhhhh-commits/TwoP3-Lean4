import TwoP3Formal.LocalBoundaryData

/-! Set and color identities for the actual local boundary. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable (H : HeptagramBagSystem G)

def localBaseBoundary (D L : Set V) : Set V :=
  (⋃ i : Fin 3, boundaryCorePart (G := G) H.bag D (localSmallIndex i)) ∪ L

theorem localBoundaryParts_union (D L : Set V) (P : MultipartitePresentation (G.induce L)) :
    (⋃ i, H.localBoundaryParts D L P i) = H.localBaseBoundary D L := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    cases i with
    | inl i => exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
    | inr i => exact Or.inr hi.choose
  · intro hv
    rcases hv with hv | hv
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
      exact Set.mem_iUnion.mpr ⟨Sum.inl i, hi⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inr (P.bag ⟨v, hv⟩), hv, rfl⟩

theorem localBaseBoundary_sub_neighborhood (D L : Set V)
    (hLN : L ⊆ externalNeighborhood G D) :
    H.localBaseBoundary D L ⊆ externalNeighborhood G D := by
  intro v hv
  rcases hv with hv | hv
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    exact hi.choose_spec.1
  · exact hLN hv

private theorem opposite_small : ∀ (two : Bool) (t r : Fin 7),
    LocalActiveType two t → (r = t - 3 ∨ r = t + 3) →
      ∃ j : Fin 3, localSmallIndex j = r := by
  unfold LocalActiveType localSmallIndex
  decide +kernel

private theorem small_ne_active : ∀ (two : Bool) (i : Fin 3) (t : Fin 7),
    LocalActiveType two t → localSmallIndex i ≠ t := by
  unfold LocalActiveType localSmallIndex
  decide +kernel

theorem localOppositeBoundary_sub_base (D L : Set V) {two : Bool} {t : Fin 7}
    (ht : LocalActiveType two t) : H.localOppositeBoundary D t ⊆ H.localBaseBoundary D L := by
  intro v hv
  obtain ⟨hvW, hvN, hvb⟩ := mem_localOppositeBoundary.mp hv
  obtain ⟨i, hi⟩ := opposite_small two t (H.bag ⟨v, hvW⟩) ht hvb
  exact Or.inl (Set.mem_iUnion.mpr ⟨i, hvW, hvN, hi.symm⟩)

theorem boundaryCorePart_disjoint (D : Set V) {i j : Fin 7} (hij : i ≠ j) :
    Disjoint (boundaryCorePart (G := G) H.bag D i) (boundaryCorePart (G := G) H.bag D j) := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  obtain ⟨hvW, _, hvi⟩ := hv
  obtain ⟨hwW, _, hwj⟩ := hw
  exact hij (hvi.symm.trans hwj)

theorem localBaseBoundary_disjoint_active (D L : Set V) {two : Bool} {t : Fin 7}
    (ht : LocalActiveType two t) (hLK : ∀ v ∈ L, H.IsCompleteVertex v) :
    Disjoint (H.localBaseBoundary D L) (boundaryCorePart (G := G) H.bag D t) := by
  apply Set.disjoint_left.mpr
  intro v hv hvt
  rcases hv with hv | hv
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    exact Set.disjoint_left.mp (H.boundaryCorePart_disjoint D (small_ne_active two i t ht)) hi hvt
  · exact H.completeVertex_not_in_carrier (hLK v hv) hvt.choose

variable {H}

theorem LocalBoundaryGeometry.boundary_cover {D : Set V} {two : Bool}
    (geo : H.LocalBoundaryGeometry D two) (L : Set V)
    (hN : externalNeighborhood G D ⊆ H.carrier ∪ L) :
    ∀ v ∈ externalNeighborhood G D,
      v ∈ H.localBaseBoundary D L ∨ v ∈ boundaryCorePart (G := G) H.bag D 4 ∨
        (two = true ∧ v ∈ boundaryCorePart (G := G) H.bag D 5) := by
  intro v hvN
  rcases hN hvN with hvW | hvL
  · have hvD : ∃ x ∈ D, G.Adj x (⟨v, hvW⟩ : H.carrier) := by
      obtain ⟨x, hxD, hvx⟩ := hvN.2
      exact ⟨x, hxD, hvx.symm⟩
    rcases geo.support ⟨v, hvW⟩ hvD with h0 | h1 | h2 | h4 | ⟨htwo, h5⟩
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨0, hvW, hvN, h0⟩))
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨1, hvW, hvN, h1⟩))
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨2, hvW, hvN, h2⟩))
    · exact Or.inr (Or.inl ⟨hvW, hvN, h4⟩)
    · exact Or.inr (Or.inr ⟨htwo, hvW, hvN, h5⟩)
  · exact Or.inl (Or.inr hvL)

theorem LocalBoundaryGeometry.opposite_complete_base_rest {D : Set V} {two : Bool}
    (geo : H.LocalBoundaryGeometry D two) (L : Set V)
    (hLK : ∀ v ∈ L, H.IsCompleteVertex v) {t : Fin 7} (ht : LocalActiveType two t)
    {a y : V} (ha : a ∈ H.localOppositeBoundary D t) (hy : y ∈ H.localBaseBoundary D L)
    (hyn : y ∉ H.localOppositeBoundary D t) : G.Adj a y := by
  obtain ⟨haW, haN, hat⟩ := mem_localOppositeBoundary.mp ha
  rcases hy with hy | hy
  · obtain ⟨j, hyW, hyN, hyj⟩ := Set.mem_iUnion.mp hy
    obtain ⟨i, hai⟩ := opposite_small two t (H.bag ⟨a, haW⟩) ht hat
    apply geo.small_complete i j ?_ ⟨haW, haN, hai.symm⟩ ⟨hyW, hyN, hyj⟩
    intro hij
    apply hyn
    apply mem_localOppositeBoundary.mpr
    refine ⟨hyW, hyN, ?_⟩
    have he : H.bag ⟨y, hyW⟩ = H.bag ⟨a, haW⟩ := hyj.trans (hij ▸ hai)
    exact he ▸ hat
  · exact (hLK y hy ⟨a, haW⟩).symm

theorem occurs_opposite_boundary_nonempty (H : HeptagramBagSystem G) {D : Set V} {t : Fin 7}
    (hDW : D ⊆ H.carrierᶜ) (hex : H.OccursIn D t) :
    (boundaryCorePart (G := G) H.bag D (t - 3)).Nonempty ∧
      (boundaryCorePart (G := G) H.bag D (t + 3)).Nonempty := by
  obtain ⟨v, hvD, z, p, hp⟩ := hex
  constructor
  · obtain ⟨a, ha, hva⟩ := hp.first_minus
    exact ⟨a, a.property, ⟨fun haD => hDW haD a.property, v, hvD, hva.symm⟩, ha⟩
  · obtain ⟨a, ha, hva⟩ := hp.first_plus
    exact ⟨a, a.property, ⟨fun haD => hDW haD a.property, v, hvD, hva.symm⟩, ha⟩

theorem FixedCoreColoring.boundary_part_color {q : ℕ} (g : H.FixedCoreColoring q)
    {D : Set V} {i : Fin 7} {v : V}
    (hv : v ∈ boundaryCorePart (G := G) H.bag D i) (hc : v ∈ H.coloringCore) :
    g.coloring ⟨v, hc⟩ = g.bagColor i := by
  obtain ⟨hvW, _, hvi⟩ := hv
  exact (g.on_core ⟨v, hvW⟩).trans (congrArg g.bagColor hvi)

end HeptagramBagSystem
end TwoP3
