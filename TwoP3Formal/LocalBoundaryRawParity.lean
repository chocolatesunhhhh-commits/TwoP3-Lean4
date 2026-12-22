import TwoP3Formal.LocalBoundaryGeometry

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

private theorem small_opposite_assignment : ∀ (two : Bool) (j : Fin 3),
    ¬(two = false ∧ j = 2) → ∃ t f : Fin 7,
      LocalActiveType two t ∧ (f = 3 ∨ f = 6) ∧
        (f = t - 2 ∨ f = t + 2) ∧
        (localSmallIndex j = t - 3 ∨ localSmallIndex j = t + 3) := by
  unfold LocalActiveType localSmallIndex
  decide +kernel

private theorem small_near_or_opposite : ∀ (two : Bool) (j : Fin 3) (t : Fin 7),
    LocalActiveType two t →
      (localSmallIndex j = t - 3 ∨ localSmallIndex j = t + 3) ∨
      (localSmallIndex j = t - 2 ∨ localSmallIndex j = t - 1 ∨
        localSmallIndex j = t + 1 ∨ localSmallIndex j = t + 2) := by
  unfold LocalActiveType localSmallIndex
  decide +kernel

/-- Before the central boundary vertices are admitted into the path
interior, every raw boundary part already has the required even parity. -/
theorem LocalBoundaryGeometry.raw_part_paths_even {D : Set V} {two : Bool}
    (h : H.LocalBoundaryGeometry D two) (hG : OddHoleFree G) (hDW : D ⊆ H.carrierᶜ)
    (L : Set V) (P : MultipartitePresentation (G.induce L))
    (hLK : ∀ v ∈ L, H.IsCompleteVertex v)
    (i : Fin 3 ⊕ Fin P.parts) {a b : V}
    (ha : a ∈ H.localBoundaryParts D L P i) (hb : b ∈ H.localBoundaryParts D L P i)
    (q : G.Walk a b) (hq : InducedWalk q) (hqD : InteriorIn q D) : Even q.length := by
  cases i with
  | inl j =>
    obtain ⟨haW, haN, haj⟩ := ha
    obtain ⟨hbW, hbN, hbj⟩ := hb
    let a' : H.carrier := ⟨a, haW⟩
    let b' : H.carrier := ⟨b, hbW⟩
    have haD : ∃ x ∈ D, G.Adj x a' := H.boundaryCorePart_neighbor ⟨haW, haN, haj⟩
    have hbD : ∃ x ∈ D, G.Adj x b' := H.boundaryCorePart_neighbor ⟨hbW, hbN, hbj⟩
    by_cases hs : two = false ∧ j = 2
    · rcases hs with ⟨rfl, rfl⟩
      apply H.same_bag_paths_even_of_two_missing hG D hDW 2 ?_ a' b' haj hbj q hq hqD
      intro c hc
      apply H.normalized_boundary_missing D false h.support c
      rcases hc with hc | hc
      · exact Or.inl hc
      · exact Or.inr (Or.inr ⟨rfl, hc⟩)
    · obtain ⟨t, f, ht, hfmiss, hft, hjt⟩ := small_opposite_assignment two j hs
      apply H.opposite_boundary_paths_even hG D hDW t f hft ?_ (h.central t ht) ?_
        (h.opposite_complete t ht) (h.hits t ht) a' b'
        (by simpa only [a', haj] using hjt) (haj.trans hbj.symm) haD hbD q hq hqD
      · intro c hc
        exact H.normalized_boundary_missing D two h.support c
          (hfmiss.elim (fun hf => Or.inl (hc.trans hf)) (fun hf => Or.inr (Or.inl (hc.trans hf))))
      · intro z hz hzD c hc
        apply h.central_complete t ht z hz hzD c
        exact hft.elim (fun hf => Or.inl (hc.trans hf))
          (fun hf => Or.inr (Or.inr (Or.inr (hc.trans hf))))
  | inr i =>
    exact H.complete_vertex_paths_even_of_missing_bag hG D hDW 6
      (fun c hc => H.normalized_boundary_missing D two h.support c (Or.inr (Or.inl hc)))
      (hLK a ha.choose) (hLK b hb.choose) (P.ambientParts_stable i ha hb) q hq hqD

/-- Each central boundary vertex either sees both endpoints of a raw part,
or a preceding path through the component contains a common neighbor. -/
theorem LocalBoundaryGeometry.raw_part_central_extensions {D : Set V} {two : Bool}
    (h : H.LocalBoundaryGeometry D two)
    (L : Set V) (P : MultipartitePresentation (G.induce L))
    (hLK : ∀ v ∈ L, H.IsCompleteVertex v)
    (i : Fin 3 ⊕ Fin P.parts) {a b : V}
    (ha : a ∈ H.localBoundaryParts D L P i) (hb : b ∈ H.localBoundaryParts D L P i)
    (x : V) (hx : x ∈ H.localCentralBoundary D two) :
    (G.Adj a x ∧ G.Adj b x) ∨
      (∀ p : G.Walk a x, InducedWalk p → InteriorIn p D →
        ∃ z ∈ p.support, G.Adj a z ∧ G.Adj b z) := by
  obtain ⟨t, ht, hxW, hxN, hxt⟩ := hx
  let x' : H.carrier := ⟨x, hxW⟩
  cases i with
  | inl j =>
    obtain ⟨haW, haN, haj⟩ := ha
    obtain ⟨hbW, hbN, hbj⟩ := hb
    let a' : H.carrier := ⟨a, haW⟩
    let b' : H.carrier := ⟨b, hbW⟩
    have haD : ∃ z ∈ D, G.Adj z a' := H.boundaryCorePart_neighbor ⟨haW, haN, haj⟩
    have hbD : ∃ z ∈ D, G.Adj z b' := H.boundaryCorePart_neighbor ⟨hbW, hbN, hbj⟩
    have hxD : ∃ z ∈ D, G.Adj z x' := H.boundaryCorePart_neighbor ⟨hxW, hxN, hxt⟩
    rcases small_near_or_opposite two j t ht with hopp | hnear
    · right
      exact (h.hits t ht).common_neighbor_on_core_path (h.opposite_complete t ht) a' b' x'
        (by simpa only [a', haj] using hopp) (by simpa only [b', hbj] using hopp)
        hxt haD hbD hxD
    · left
      exact ⟨(h.central_complete t ht x' hxt hxD a'
          (by simpa only [a', haj] using hnear)).symm,
        (h.central_complete t ht x' hxt hxD b'
          (by simpa only [b', hbj] using hnear)).symm⟩
  | inr i => exact Or.inl ⟨hLK a ha.choose x', hLK b hb.choose x'⟩

end HeptagramBagSystem
end TwoP3
