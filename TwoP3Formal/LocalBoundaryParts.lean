import TwoP3Formal.LocalBoundaryExtensionParity
import TwoP3Formal.NoVBoundary

/-! The actual boundary parts in the normalized one- and two-type cases. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

def LocalActiveType (two : Bool) (t : Fin 7) : Prop :=
  t = 4 ∨ two = true ∧ t = 5

def NormalizedBoundarySupport (two : Bool) (i : Fin 7) : Prop :=
  i = 0 ∨ i = 1 ∨ i = 2 ∨ LocalActiveType two i

def localSmallIndex : Fin 3 → Fin 7 := ![0, 1, 2]

theorem localSmallIndex_injective : Function.Injective localSmallIndex := by decide

namespace HeptagramBagSystem
variable (H : HeptagramBagSystem G)

def localBoundaryParts (D L : Set V) (P : MultipartitePresentation (G.induce L)) :
    Fin 3 ⊕ Fin P.parts → Set V :=
  Sum.elim (fun i => boundaryCorePart (G := G) H.bag D (localSmallIndex i)) P.ambientParts

def localCentralBoundary (D : Set V) (two : Bool) : Set V :=
  {v | ∃ t, LocalActiveType two t ∧ v ∈ boundaryCorePart (G := G) H.bag D t}

def localComponentPiece (G : SimpleGraph V) (D : Set V) : Set V :=
  D ∪ externalNeighborhood G D

theorem boundaryCorePart_neighbor {D : Set V} {i : Fin 7} {a : V}
    (ha : a ∈ boundaryCorePart (G := G) H.bag D i) : ∃ x ∈ D, G.Adj x a := by
  obtain ⟨_, haN, _⟩ := ha
  obtain ⟨x, hxD, hax⟩ := haN.2
  exact ⟨x, hxD, hax.symm⟩

theorem localBoundaryParts_sub_piece (D L : Set V)
    (P : MultipartitePresentation (G.induce L)) (hLN : L ⊆ externalNeighborhood G D) :
    ∀ i, H.localBoundaryParts D L P i ⊆ localComponentPiece G D := by
  intro i u hu
  cases i with
  | inl i => exact Or.inr hu.choose_spec.1
  | inr i => exact Or.inr (hLN hu.choose)

theorem localBoundaryParts_stable (D L : Set V)
    (P : MultipartitePresentation (G.induce L)) :
    ∀ i, ∀ {u v}, u ∈ H.localBoundaryParts D L P i →
      v ∈ H.localBoundaryParts D L P i → ¬G.Adj u v := by
  intro i u v hu hv
  cases i with
  | inl i =>
    obtain ⟨huW, _, hui⟩ := hu
    obtain ⟨hvW, _, hvi⟩ := hv
    exact H.axioms.same_bag_nonadjacent ⟨u, huW⟩ ⟨v, hvW⟩ (hui.trans hvi.symm)
  | inr i => exact P.ambientParts_stable i hu hv

theorem localBoundaryParts_complete (D L : Set V)
    (P : MultipartitePresentation (G.induce L))
    (hLK : ∀ v ∈ L, H.IsCompleteVertex v)
    (hcore : ∀ i j : Fin 3, i ≠ j → ∀ {u v},
      u ∈ boundaryCorePart (G := G) H.bag D (localSmallIndex i) →
      v ∈ boundaryCorePart (G := G) H.bag D (localSmallIndex j) → G.Adj u v) :
    CompleteParts G (H.localBoundaryParts D L P) := by
  intro i j hij u v hu hv
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hcore i j (fun he => hij (congrArg Sum.inl he)) hu hv
    | inr j => exact (hLK v hv.choose ⟨u, hu.choose⟩).symm
  | inr i =>
    cases j with
    | inl j => exact hLK u hu.choose ⟨v, hv.choose⟩
    | inr j => exact P.ambientParts_complete (fun he => hij (congrArg Sum.inr he)) hu hv

theorem localBoundary_cover (D L : Set V) (P : MultipartitePresentation (G.induce L))
    (two : Bool) (hN : externalNeighborhood G D ⊆ H.carrier ∪ L)
    (hsupp : ∀ w : H.carrier, (∃ x ∈ D, G.Adj x w) →
      NormalizedBoundarySupport two (H.bag w)) :
    ∀ v ∈ localComponentPiece G D, v ∉ ⋃ i, H.localBoundaryParts D L P i →
      v ∈ D ∪ H.localCentralBoundary D two := by
  intro v hv hn
  rcases hv with hvD | hvN
  · exact Or.inl hvD
  rcases hN hvN with hvW | hvL
  · let w : H.carrier := ⟨v, hvW⟩
    have hwD : ∃ x ∈ D, G.Adj x w := by
      obtain ⟨x, hxD, hvx⟩ := hvN.2
      exact ⟨x, hxD, hvx.symm⟩
    rcases hsupp w hwD with hw | hw | hw | ht
    · exact (hn (Set.mem_iUnion.mpr ⟨Sum.inl 0, hvW, hvN, hw⟩)).elim
    · exact (hn (Set.mem_iUnion.mpr ⟨Sum.inl 1, hvW, hvN, hw⟩)).elim
    · exact (hn (Set.mem_iUnion.mpr ⟨Sum.inl 2, hvW, hvN, hw⟩)).elim
    · exact Or.inr ⟨H.bag w, ht, hvW, hvN, rfl⟩
  · exact (hn (Set.mem_iUnion.mpr ⟨Sum.inr (P.bag ⟨v, hvL⟩), hvL, rfl⟩)).elim

private theorem normalized_missing : ∀ (two : Bool) (i : Fin 7),
    (i = 3 ∨ i = 6 ∨ two = false ∧ i = 5) → ¬NormalizedBoundarySupport two i := by
  unfold NormalizedBoundarySupport LocalActiveType
  decide

theorem normalized_boundary_missing (D : Set V) (two : Bool)
    (hsupp : ∀ w : H.carrier, (∃ x ∈ D, G.Adj x w) →
      NormalizedBoundarySupport two (H.bag w)) (w : H.carrier)
    (hw : H.bag w = 3 ∨ H.bag w = 6 ∨ two = false ∧ H.bag w = 5) :
    ∀ x ∈ D, ¬G.Adj w.val x := by
  intro x hx hwx
  exact normalized_missing two (H.bag w) hw (hsupp w ⟨x, hx, hwx.symm⟩)

end HeptagramBagSystem
end TwoP3
