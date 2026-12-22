import TwoP3Formal.CentralMarkedOffsets
import TwoP3Formal.MarkedParity
import TwoP3Formal.NoTail
import TwoP3Formal.PathObstructionTheorem
import TwoP3Formal.YStability

/-! The marked-path argument in Lemma n7.9, with all preceding path
lemmas instantiated on actual induced subpaths. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

private theorem two_step_not_Y : ∀ t i : Fin 7,
    (i = t - 2 ∨ i = t + 2) → ¬YSupport t i := by decide +kernel

theorem IsVVertex.misses_two_step_of_central {t : Fin 7} {v : V}
    (hv : H.IsVVertex t v) (hG : Admissible G)
    (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hc : H.MeetsBag v t) (w : H.carrier)
    (hw : H.bag w = t - 2 ∨ H.bag w = t + 2) : ¬G.Adj v w := by
  intro hvw
  have hy := hv.isY_of_central_neighbor hG hT hmax hc
  exact two_step_not_Y t (H.bag w) hw ((hy.support (H.bag w)).mp ⟨w, rfl, hvw⟩)

private theorem opposite_not_consecutive : ∀ r i j : Fin 7,
    ThreeConsecutive r i → ThreeConsecutive r j → HeptaOpposite i j → False := by
  decide +kernel

/-- A path between opposite core bags, with only one possible V-type
internally, must actually encounter that V-type. -/
theorem path_meets_type_of_opposite_ends (H : HeptagramBagSystem G)
    (hconf : NoVConfinement H) {t : Fin 7} (u v : H.carrier)
    (hopp : HeptaOpposite (H.bag u) (H.bag v))
    (p : G.Walk u.val v.val) (hp : InducedWalk p)
    (hint : ∀ k, 0 < k → k < p.length → p.getVert k ∉ H.carrier ∧
      ¬H.IsCompleteVertex (p.getVert k) ∧ ∀ s, H.IsVVertex s (p.getVert k) → s = t) :
    ∃ k, 0 < k ∧ k < p.length ∧ H.IsVVertex t (p.getVert k) := by
  classical
  by_contra hnone
  have hNV : ∀ k, 0 < k → k < p.length → H.ObstructionInternal (p.getVert k) := by
    intro k hk0 hkl
    have hh := hint k hk0 hkl
    refine ⟨hh.1, hh.2.1, ?_⟩
    intro s hs
    exact hnone ⟨k, hk0, hkl, hh.2.2 s hs ▸ hs⟩
  have hne : u.val ≠ v.val := fun hh => hopp.ne (congrArg H.bag (Subtype.ext hh))
  have hn0 : p.length ≠ 0 := fun hh => hne (p.eq_of_length_eq_zero hh)
  have hn1 : p.length ≠ 1 := fun hh =>
    H.axioms.nonadjacent_of_opposite u v hopp (p.adj_of_length_eq_one hh)
  have hn : 2 ≤ p.length := by omega
  obtain ⟨r, hr⟩ := hconf (pathInterior p) (pathInterior_connected p hn) (by
    rintro x ⟨k, hk0, hkl, rfl⟩
    exact hNV k hk0 hkl)
  apply opposite_not_consecutive r (H.bag u) (H.bag v) ?_ ?_ hopp
  · apply hr u
    refine ⟨p.getVert 1, ⟨1, by omega, by omega, rfl⟩, ?_⟩
    simpa only [SimpleGraph.Walk.getVert_zero] using (p.adj_getVert_succ (i := 0) (by omega)).symm
  · apply hr v
    refine ⟨p.getVert (p.length - 1), ⟨p.length - 1, by omega, by omega, rfl⟩, ?_⟩
    simpa only [show p.length - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length]
      using p.adj_getVert_succ (i := p.length - 1) (by omega)

/-- The parity conclusion in n7.9. This is the full marked-path argument;
only the possible V-types of the actual internal vertices are prescribed. -/
theorem one_type_two_step_paths_even (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {t : Fin 7} (u v : H.carrier) (hu : H.bag u = t - 2) (hv : H.bag v = t + 2)
    (p : G.Walk u.val v.val) (hp : InducedWalk p)
    (hint : ∀ k, 0 < k → k < p.length → p.getVert k ∉ H.carrier ∧
      ¬H.IsCompleteVertex (p.getVert k) ∧ ∀ s, H.IsVVertex s (p.getVert k) → s = t) :
    Even p.length := by
  classical
  have hconf := H.noVConfinement hG hT hmax
  have hblock : H.NonVNearPathObstruction := by
    intro u v t p hp hv hint hnear
    exact H.nonVNearPathObstruction hG hT hmax p hp hv hint hnear
  have hopp : HeptaOpposite (H.bag u) (H.bag v) := by
    rw [hu, hv]; fin_cases t <;> decide
  have hnon : ¬G.Adj u v := H.axioms.nonadjacent_of_opposite u v hopp
  have hPV := H.path_meets_type_of_opposite_ends hconf u v hopp p hp hint
  obtain ⟨z, hz, huz, hvz⟩ := H.axioms.common_neighbor t t (Or.inr (Or.inl rfl)) u v hu hv
  have hzout : z.val ∉ p.support := not_mem_support_of_interior_avoids p
    (R := H.carrierᶜ) (fun k hk0 hkl => (hint k hk0 hkl).1)
    (fun hh => hh z.property)
    (fun hh => huz.ne (Subtype.ext hh.symm))
    (fun hh => hvz.ne (Subtype.ext hh.symm))
  let A : ℕ → Prop := fun i => G.Adj z (p.getVert i)
  let P : ℕ → Prop := fun i => H.IsVVertex t (p.getVert i)
  have hA0 : A 0 := by simpa [A] using huz.symm
  have hAn : A p.length := by simpa [A] using hvz.symm
  have hNV (k : ℕ) (hk0 : 0 < k) (hkl : k < p.length) (hn : ¬P k) :
      H.ObstructionInternal (p.getVert k) := by
    have hh := hint k hk0 hkl
    refine ⟨hh.1, hh.2.1, ?_⟩
    intro j hj
    apply hn
    change H.IsVVertex t (p.getVert k)
    exact hh.2.2 j hj ▸ hj
  have hgap : ∀ i j, i < j → j ≤ p.length → A i → A j →
      (∀ k, i < k → k < j → ¬A k) → j ≠ i + 1 → Even (j - i) := by
    intro i j hij hj hAi hAj hno hj1
    let q := walkSegment p i j hij.le
    have hq := hp.walkSegment i j hij.le hj
    have hql : q.length = j - i := walkSegment_length p i j hij.le hj
    have hnq : ¬G.Adj (p.getVert i) (p.getVert j) := by
      intro hadj
      have hh := hp.2 i j (hij.le.trans hj) hj hadj
      omega
    have hh := hG.2.even_of_external_common_neighbor q hq hnq z
      (fun hzm => hzout (walkSegment_support_subset p i j hij.le z.val hzm)) hAi hAj (by
        intro k hk0 hkl
        have hkl' : k < j - i := by rwa [hql] at hkl
        rw [walkSegment_getVert p i j hij.le k (by omega)]
        exact hno _ (by omega) (by omega))
    rwa [hql] at hh
  have no_boundary_edge (l r : ℕ) (hb : MarkedBlock P p.length l r)
      (hrl : r = l + 1) (hAl : A l) (hAr : A r) : False := by
    have hadj : G.Adj (p.getVert l) (p.getVert r) := by
      rw [hrl]
      exact p.adj_getVert_succ (by have := hb.bounded; omega)
    rcases hb.left with hl | hl <;> rcases hb.right with hr | hr
    · rw [hl, hr, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at hadj
      exact hnon hadj
    · have hy := hr.misses_two_step_of_central hG hT hmax ⟨z, hz, hAr.symm⟩ u (Or.inl hu)
      apply hy
      simpa only [hl, SimpleGraph.Walk.getVert_zero] using hadj.symm
    · have hy := hl.misses_two_step_of_central hG hT hmax ⟨z, hz, hAl.symm⟩ v (Or.inr hv)
      apply hy
      simpa only [hr, SimpleGraph.Walk.getVert_length] using hadj
    · have hyl := hl.isY_of_central_neighbor hG hT hmax ⟨z, hz, hAl.symm⟩
      have hyr := hr.isY_of_central_neighbor hG hT hmax ⟨z, hz, hAr.symm⟩
      exact Y_same_type_nonadjacent hyl hyr hG hadj
  have block_even (l r : ℕ) (hb : MarkedBlock P p.length l r)
      (he : (adjacentMarks A l r).Nonempty) : Even (r - l) := by
    have hlen : 2 ≤ r - l := by
      apply le_of_not_gt
      intro hlen
      have hrl : r = l + 1 := by have := hb.increasing; omega
      obtain ⟨i, hi⟩ := he
      obtain ⟨hli, hir, hAi, hAi1⟩ := (mem_adjacentMarks A l r i).mp hi
      have hil : i = l := by omega
      subst i
      exact no_boundary_edge l r hb hrl hAi (hrl.symm ▸ hAi1)
    let q := walkSegment p l r hb.increasing.le
    have hq := hp.walkSegment l r hb.increasing.le hb.bounded
    have hql : q.length = r - l := walkSegment_length p l r hb.increasing.le hb.bounded
    have hnq : ¬G.Adj (p.getVert l) (p.getVert r) := by
      intro hadj
      have hh := hp.2 l r (hb.increasing.le.trans hb.bounded) hb.bounded hadj
      omega
    have hqNV : ∀ k, 0 < k → k < q.length → H.ObstructionInternal (q.getVert k) := by
      intro k hk0 hkl
      have hkl' : k < r - l := by rwa [hql] at hkl
      rw [walkSegment_getVert p l r hb.increasing.le k (by omega)]
      exact hNV _ (by omega) (by have := hb.bounded; omega)
        (hb.no_internal _ (by omega) (by omega))
    have hqNVr : ∀ k, 0 < k → k < q.reverse.length → H.ObstructionInternal (q.reverse.getVert k) := by
      intro k hk0 hkl
      have hkl' : k < q.length := by simpa using hkl
      rw [SimpleGraph.Walk.getVert_reverse]
      exact hqNV _ (by omega) (by omega)
    have hqe : Even q.length := by
      rcases hb.left with hl | hl <;> rcases hb.right with hr | hr
      · obtain ⟨k, hk0, hkl, hk⟩ := hPV
        exact False.elim (hb.no_internal k (by omega) (by omega) hk)
      · subst l
        exact H.two_step_paths_even_of_internal_nonV hG.2 hconf hr
          ⟨p.getVert 0, by simpa using u.property⟩ (Or.inl (by simpa using hu)) q hq hnq hqNV
      · subst r
        have hh := H.two_step_paths_even_of_internal_nonV hG.2 hconf hl
          ⟨p.getVert p.length, by simpa using v.property⟩ (Or.inr (by simpa using hv))
          q.reverse hq.reverse (fun ha => hnq ha.symm) hqNVr
        simpa using hh
      · exact H.same_type_paths_even_of_internal_nonV hG.2 hconf hblock hl hr q hq hnq hqNV
    rwa [hql] at hqe
  apply marked_path_even A P p.length hA0 hAn hgap block_even
  intro l r hb he a b hla hab hbr hAa hAb hleft hright
  have hablt : a < b := by
    obtain ⟨i, hi⟩ := he
    obtain ⟨hli, hir, hAi, hAi1⟩ := (mem_adjacentMarks A l r i).mp hi
    have hai : a ≤ i := le_of_not_gt (fun hh => hleft i hli hh hAi)
    have hib : i + 1 ≤ b := le_of_not_gt (fun hh => hright (i + 1) hh (by omega) hAi1)
    omega
  constructor
  · rcases hb.left with hl | hl
    · have ha0 : a = 0 := by
        have hn : ¬0 < a := fun hh => hleft 0 (by omega) hh hA0
        omega
      simp [hl, ha0]
    · apply H.even_offset_to_first_central_neighbor hG.2 hconf hblock p hp z hz hzout
        l a hla (by have := hb.bounded; omega) hl hAa hleft
      intro k hlk hka
      exact hNV k (by omega) (by have := hb.bounded; omega)
        (hb.no_internal k hlk (by omega))
  · rcases hb.right with hr | hr
    · have hbn : b = p.length := by
        have hn : ¬b < p.length := fun hh => hright p.length hh (by omega) hAn
        omega
      simp [hr, hbn]
    · apply H.even_offset_from_last_central_neighbor hG.2 hconf hblock p hp z hz hzout
        b r hbr hb.bounded hr hAb hright
      intro k hbk hkr
      exact hNV k (by omega) (by have := hb.bounded; omega)
        (hb.no_internal k (by omega) hkr)

end HeptagramBagSystem
end TwoP3
