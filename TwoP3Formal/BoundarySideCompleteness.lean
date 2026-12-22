import TwoP3Formal.ComponentNeighborhoods

/-! The boundary completeness argument of manuscript Lemma n7.8. -/
namespace TwoP3
open SimpleGraph
namespace HeptagramBagSystem
variable {V : Type*} {G : SimpleGraph V} {H : HeptagramBagSystem G}

private theorem two_step_opposite_distinct : ∀ t i j : Fin 7,
    (i = t - 2 ∨ i = t + 2) → (j = t - 3 ∨ j = t + 3) → i ≠ j := by
  decide +kernel

/-- The one-vertex classification makes a two-step neighbor of a V-vertex
complete to all its opposite neighbors. -/
theorem IsVVertex.two_step_neighbor_complete {t : Fin 7} {v : V}
    (hv : H.IsVVertex t v) (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G))
    (hmax : H.IsMaximal) (w n : H.carrier)
    (hw : H.bag w = t - 2 ∨ H.bag w = t + 2)
    (hn : H.bag n = t - 3 ∨ H.bag n = t + 3)
    (hvw : G.Adj v w) (hvn : G.Adj v n) : G.Adj w n := by
  obtain ⟨z, p, hp⟩ := hv
  rcases H.single_vertex_classification hG hT hmax v hp.first_outside with hc | ⟨j, hy⟩ | ⟨r, _, hc⟩
  · exact (hp.first_not_complete hc).elim
  · have hj := H.tail_type_of_Y j t hy hp
    subst j
    have hs := (hy.support (H.bag w)).mp ⟨w, rfl, hvw⟩
    have hm : ∀ t i : Fin 7, (i = t - 2 ∨ i = t + 2) → ¬YSupport t i := by decide
    exact (hm t (H.bag w) hw hs).elim
  · exact hc w n hvw hvn (two_step_opposite_distinct t _ _ hw hn)

private theorem matching_labels_distinct : ∀ t i j : Fin 7,
    ((i = t - 2 ∧ j = t - 3) ∨ (i = t + 2 ∧ j = t + 3)) → i ≠ j := by
  decide +kernel

theorem IsVVertex.matching_boundary_complete_via_nonV_region {t : Fin 7} {v : V}
    (hv : H.IsVVertex t v) (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G))
    (hmax : H.IsMaximal) (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction)
    {X : Set V} (hX : (G.induce X).Connected)
    (hXV : ∀ x ∈ X, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀ j, ¬H.IsVVertex j x)
    (hvX : ∃ x ∈ X, G.Adj v x)
    (w n : H.carrier)
    (hlabels : (H.bag w = t - 2 ∧ H.bag n = t - 3) ∨
      (H.bag w = t + 2 ∧ H.bag n = t + 3))
    (hwX : ∃ x ∈ X, G.Adj x w) (hvn : G.Adj v n) : G.Adj w n := by
  have hw : H.bag w = t - 2 ∨ H.bag w = t + 2 := hlabels.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hn : H.bag n = t - 3 ∨ H.bag n = t + 3 := hlabels.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  by_cases hvw : G.Adj v w
  · exact hv.two_step_neighbor_complete hG hT hmax w n hw hn hvw hvn
  by_contra hwn
  have hnX : ∀ x ∈ X, ¬G.Adj n.val x := by
    obtain ⟨r, hr⟩ := hconf X hX hXV
    have hr' : ∀ a : H.carrier, (∃ x ∈ X, G.Adj a.val x) → ThreeConsecutive r (H.bag a) := by
      intro a ha
      obtain ⟨x, hx, hax⟩ := ha
      exact hr a ⟨x, hx, hax.symm⟩
    intro x hx hnx
    have hnX' : ∃ x ∈ X, G.Adj n.val x := ⟨x, hx, hnx⟩
    have hwX' : ∃ x ∈ X, G.Adj w.val x := by
      obtain ⟨x, hx, hxw⟩ := hwX
      exact ⟨x, hx, hxw.symm⟩
    rcases hlabels with ⟨hw', hn'⟩ | ⟨hw', hn'⟩
    · exact hwn (H.axioms.component_consecutive_neighbors_complete hG.2
        (fun x hx => (hXV x hx).1) hX.preconnected r hr' n w hnX' hwX'
        (by rw [hw', hn']; ring)).symm
    · exact hwn (H.axioms.component_consecutive_neighbors_complete hG.2
        (fun x hx => (hXV x hx).1) hX.preconnected r hr' w n hwX' hnX'
        (by rw [hw', hn']; ring))
  obtain ⟨q, hq, hqX⟩ := induced_path_through_connected X hX.preconnected
    (by obtain ⟨x, hx, hxw⟩ := hwX; exact ⟨x, hx, hxw.symm⟩) hvX
  have hqeven := H.two_step_paths_even_of_confinement hG.2 hconf hX hXV hv w hw
    (fun hh => hvw hh.symm) q hq hqX
  obtain ⟨d, hd, hwd, hnd⟩ : ∃ d : H.carrier,
      (H.bag d = t - 1 ∨ H.bag d = t + 1) ∧ G.Adj w d ∧ G.Adj n d := by
    rcases hlabels with ⟨hw', hn'⟩ | ⟨hw', hn'⟩
    · obtain ⟨d, hd, hnd⟩ := (H.axioms.linked_distance_two (t - 3)).1 n hn'
      have hwd : G.Adj w d := by
        by_contra hwd
        exact H.axioms.miss_triangle (t - 3) n w d hn' (by rw [hw']; ring) hd
          (fun hh => hwn hh.symm) hwd hnd
      exact ⟨d, Or.inl (by rw [hd]; ring), hwd, hnd⟩
    · obtain ⟨d, hd, hdn⟩ := (H.axioms.linked_distance_two (t + 1)).2 n
        (by rw [hn']; ring)
      have hwd : G.Adj w d := by
        by_contra hwd
        exact H.axioms.miss_triangle (t + 1) d w n hd (by rw [hw']; ring) (by rw [hn']; ring)
          (fun hh => hwd hh.symm) hwn hdn
      exact ⟨d, Or.inr hd, hwd, hdn.symm⟩
  have hdv : ¬G.Adj d.val v := fun hh => hv.miss_near d hd hh.symm
  have hdX : ∀ x ∈ X, ¬G.Adj d.val x := by
    intro x hx hdx
    exact H.nonV_region_misses_near hblock hX hXV hv hvX x hx d hd hdx.symm
  have hnv : n.val ≠ v := hvn.ne.symm
  have hnw : n.val ≠ w.val := by
    intro heq
    exact matching_labels_distinct t _ _ hlabels
      (congrArg H.bag (Subtype.ext heq)).symm
  have hdvne : d.val ≠ v := fun heq => hv.outside (heq ▸ d.property)
  have hnq : n.val ∉ q.support := not_mem_support_of_interior_avoids q hqX
    (fun hx => (hXV n.val hx).1 n.property) hnw hnv
  have hdq : d.val ∉ q.support := not_mem_support_of_interior_avoids q hqX
    (fun hx => (hXV d.val hx).1 d.property) hwd.ne.symm hdvne
  have hqodd := hG.2.odd_of_external_three_edge_closure q hq d n hdq hnq
    hwd hnd.symm hvn.symm hwn hdv
    (fun k hk0 hkl => hdX _ (hqX k hk0 hkl))
    (fun k hk0 hkl => hnX _ (hqX k hk0 hkl))
  exact (Nat.not_even_iff_odd.mpr hqodd) hqeven

/-- All opposite neighbors of the adjacent V-vertex are complete to every
two-step neighbor of the connected non-V region. This is the local form of n7.8. -/
theorem IsVVertex.two_step_boundary_complete_via_nonV_region {t : Fin 7} {v : V}
    (hv : H.IsVVertex t v) (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G))
    (hmax : H.IsMaximal) (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction)
    {X : Set V} (hX : (G.induce X).Connected)
    (hXV : ∀ x ∈ X, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀ j, ¬H.IsVVertex j x)
    (hvX : ∃ x ∈ X, G.Adj v x)
    (w n : H.carrier)
    (hw : H.bag w = t - 2 ∨ H.bag w = t + 2)
    (hn : H.bag n = t - 3 ∨ H.bag n = t + 3)
    (hwX : ∃ x ∈ X, G.Adj x w) (hvn : G.Adj v n) : G.Adj w n := by
  rcases hw with hw | hw <;> rcases hn with hn | hn
  · exact hv.matching_boundary_complete_via_nonV_region hG hT hmax hconf hblock
      hX hXV hvX w n (Or.inl ⟨hw, hn⟩) hwX hvn
  · obtain ⟨z, q, hq⟩ := hv
    have hv : H.IsVVertex t v := ⟨z, q, hq⟩
    obtain ⟨a, ha, hva⟩ := hq.first_minus
    have hwa := hv.matching_boundary_complete_via_nonV_region hG hT hmax hconf hblock
      hX hXV hvX w a (Or.inl ⟨hw, ha⟩) hwX hva
    have han := hq.opposite_complete a n ha hva hn hvn
    exact (H.axioms.close_triangle (t + 3) n a w hn
      (by rw [ha]; fin_cases t <;> decide) (by rw [hw]; fin_cases t <;> decide)
      han.symm hwa.symm).symm
  · obtain ⟨z, q, hq⟩ := hv
    have hv : H.IsVVertex t v := ⟨z, q, hq⟩
    obtain ⟨a, ha, hva⟩ := hq.first_plus
    have hwa := hv.matching_boundary_complete_via_nonV_region hG hT hmax hconf hblock
      hX hXV hvX w a (Or.inr ⟨hw, ha⟩) hwX hva
    have hna := hq.opposite_complete n a hn hvn ha hva
    exact H.axioms.close_triangle (t + 2) w a n hw
      (by rw [ha]; ring) (by rw [hn]; fin_cases t <;> decide) hwa hna.symm
  · exact hv.matching_boundary_complete_via_nonV_region hG hT hmax hconf hblock
      hX hXV hvX w n (Or.inr ⟨hw, hn⟩) hwX hvn

end HeptagramBagSystem
end TwoP3
