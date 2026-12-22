import TwoP3Formal.HeptagramAttachments

/-! # Excluding attachments to exactly six bags -/

namespace TwoP3
open SimpleGraph
namespace FullHeptagram
variable {V : Type*} {G : SimpleGraph V} {b : V → Fin 7} {N : V → Prop}

private theorem reflect_six_support
    (hs : ∀ i, OccupiedBag b N i ↔ i ≠ 0) :
    ∀ i, OccupiedBag (fun v => -b v) N i ↔ i ≠ 0 := by
  intro i
  constructor
  · rintro ⟨v, hv, hNv⟩ hi
    have hh := (hs (b v)).mp ⟨v, rfl, hNv⟩
    exact hh (by simpa [hi] using hv)
  · intro hi
    obtain ⟨v, hv, hNv⟩ := (hs (-i)).mpr (by simpa using hi)
    exact ⟨v, by simp [hv], hNv⟩

private theorem six_neighbor (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀ i, OccupiedBag b N i ↔ i ≠ 0)
    (u : V) (hu : b u = 4) (hNu : N u)
    (j : Fin 7) (hj : j = 2 ∨ j = 5 ∨ j = 6) :
    ∃ w, b w = j ∧ N w ∧ G.Adj u w := by
  classical
  have hmiss (z : V) (hz : b z = 0) : ¬N z := by
    intro hh
    exact (hs 0).mp ⟨z,hz,hh⟩ rfl
  by_contra hn
  have hno (w : V) (hw : b w = j) (hNw : N w) : ¬G.Adj u w :=
    fun he => hn ⟨w,hw,hNw,he⟩
  have hnear : j = 4 + 1 ∨ j = 4 + 2 ∨ 4 = j + 1 ∨ 4 = j + 2 := by
    revert hj
    fin_cases j <;> decide
  obtain ⟨w, hw, huw⟩ := (h.linked_of_near 4 j hnear).1 u hu
  have hNw : ¬N w := fun hh => hno w hw hh huw
  rcases hj with rfl | rfl | rfl
  · obtain ⟨n, hn', hNn⟩ := (hs 2).mpr (by decide)
    have hcomp : BagsComplete G b 0 2 := h.complete_transfer 4 2 0 2
      (fun hh => hno n hn' hNn (hh u n hu hn')) (by decide)
    obtain ⟨z, hz⟩ := h.bag_surjective 0
    exact VertexExtension.no_neighbor_path3 hG.2 u w z n hNu hNn hNw (hmiss z hz)
      huw (hcomp z w hz hw).symm (hcomp z n hz hn')
      (h.nonadjacent_of_opposite _ _ (by rw [hu,hz]; decide)) (hno n hn' hNn)
      (h.same_bag_nonadjacent _ _ (by rw [hw,hn']))
  · obtain ⟨n, hn', hNn⟩ := (hs 1).mpr (by decide)
    obtain ⟨z, hz, hnz, hwz⟩ := h.common_neighbor 3 0 (by decide) n w hn' hw
    exact VertexExtension.no_neighbor_path3 hG.2 u w z n hNu hNn hNw (hmiss z hz)
      huw hwz hnz.symm
      (h.nonadjacent_of_opposite _ _ (by rw [hu,hz]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [hu,hn']; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [hw,hn']; decide))
  · obtain ⟨n, hn', hNn⟩ := (hs 6).mpr (by decide)
    have hcomp : BagsComplete G b 0 6 := h.complete_transfer 4 6 0 6
      (fun hh => hno n hn' hNn (hh u n hu hn')) (by decide)
    obtain ⟨z, hz⟩ := h.bag_surjective 0
    exact VertexExtension.no_neighbor_path3 hG.2 u w z n hNu hNn hNw (hmiss z hz)
      huw (hcomp z w hz hw).symm (hcomp z n hz hn')
      (h.nonadjacent_of_opposite _ _ (by rw [hu,hz]; decide)) (hno n hn' hNn)
      (h.same_bag_nonadjacent _ _ (by rw [hw,hn']))

private theorem six_anticomplete_witness (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀ i, OccupiedBag b N i ↔ i ≠ 0) :
    ∃ u c, b u = 4 ∧ N u ∧ b c = 5 ∧ N c ∧ G.Adj u c ∧
      ∀ n, b n = 6 → N n → ¬G.Adj c n := by
  obtain ⟨u, hu, hNu⟩ := (hs 4).mpr (by decide)
  obtain ⟨a, ha, hNa, hua⟩ := h.six_neighbor hG hs u hu hNu 2 (by decide)
  obtain ⟨c, hc, hNc, huc⟩ := h.six_neighbor hG hs u hu hNu 5 (by decide)
  refine ⟨u,c,hu,hNu,hc,hNc,huc,?_⟩
  intro n hn hNn hcn
  obtain ⟨z, hz, haz, hnz⟩ := h.common_neighbor 4 0 (by decide) a n ha hn
  have hNz : ¬N z := fun hh => (hs 0).mp ⟨z,hz,hh⟩ rfl
  have hun := h.close_triangle 4 u c n hu hc hn huc hcn
  have hcz := h.close_triangle 5 c n z hc hn hz hcn hnz
  apply hG.no_co2P3 (some c) (some a) (some n) (some u) (some z) none
  · exact hcn
  · exact hNu
  · exact huc.symm
  · exact hcz
  · exact hNc
  · exact hua.symm
  · exact haz
  · exact hNa
  · exact hun.symm
  · exact hnz
  · exact hNn
  · exact h.nonadjacent_of_opposite _ _ (by rw [hc,ha]; decide)
  · exact h.nonadjacent_of_opposite _ _ (by rw [ha,hn]; decide)
  · exact h.nonadjacent_of_opposite _ _ (by rw [hu,hz]; decide)
  · exact hNz

private theorem no_six_with_complete45 (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀ i, OccupiedBag b N i ↔ i ≠ 0)
    (h45 : BagsComplete G b 4 5) : False := by
  obtain ⟨u,c,hu,hNu,hc,hNc,huc,hanti⟩ := h.six_anticomplete_witness hG hs
  obtain ⟨ur,cr,hur,hNur,hcr,hNcr,hurcr,hantir⟩ :=
    h.reflect.six_anticomplete_witness hG (reflect_six_support hs)
  have hcr' : b cr = 2 := by
    have hh := neg_eq_iff_eq_neg.mp hcr
    convert hh using 1 <;> decide
  obtain ⟨n6,hn6,hN6⟩ := (hs 6).mpr (by decide)
  obtain ⟨n1,hn1,hN1⟩ := (hs 1).mpr (by decide)
  have hn56 : ¬BagsComplete G b 5 6 := fun hh => hanti n6 hn6 hN6 (hh c n6 hc hn6)
  have hn12 : ¬BagsComplete G b 1 2 := by
    intro hh
    apply hantir n1 _ hN1 (hh n1 cr hn1 hcr').symm
    rw [hn1]
    decide
  have h34 : BagsComplete G b 3 4 :=
    (h.complete_consecutive_or_two_later 3).resolve_right hn56
  have h01 : BagsComplete G b 0 1 :=
    (h.complete_consecutive_or_two_later 5).resolve_left hn56
  have h60 : BagsComplete G b 6 0 :=
    (h.complete_consecutive_or_two_later 6).resolve_right hn12
  have h35 : BagsComplete G b 3 5 := h.complete_two_of_complete_left 3 h34
  have h61 : BagsComplete G b 6 1 := h.complete_two_of_complete_left 6 h60
  obtain ⟨m,hm,hcm⟩ := (h.linked_consecutive 5).1 c hc
  have hNm : ¬N m := fun hh => hanti m hm hh hcm
  obtain ⟨a,ha,hNa⟩ := (hs 3).mpr (by decide)
  obtain ⟨d,hd,hNd,had⟩ := h.reflect.six_neighbor hG (reflect_six_support hs) a
    (by rw [ha]; decide) hNa 6 (by decide)
  have hd' : b d = 1 := by
    have hh := neg_eq_iff_eq_neg.mp hd
    convert hh using 1 <;> decide
  have hum := h.close_triangle 4 u c m hu hc hm (h45 u c hu hc) hcm
  apply hG.no_co2P3 (some a) (some m) none (some u) (some d) (some c)
  · exact hNa
  · exact h45 u c hu hc
  · exact h34 a u ha hu
  · exact had
  · exact h35 a c ha hc
  · exact hum.symm
  · exact h61 m d hm hd'
  · exact hcm.symm
  · exact hNu
  · exact hNd
  · exact hNc
  · exact h.nonadjacent_of_opposite _ _ (by rw [ha,hm]; decide)
  · exact hNm
  · exact h.nonadjacent_of_opposite _ _ (by rw [hu,hd']; decide)
  · exact h.nonadjacent_of_opposite _ _ (by rw [hd',hc]; decide)

/-- The six-bag branch with its unique empty bag labeled zero. -/
theorem no_six_support (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀ i, OccupiedBag b N i ↔ i ≠ 0) : False := by
  rcases h.complete_consecutive_or_two_later 2 with hc | hc
  · apply h.reflect.no_six_with_complete45 hG (reflect_six_support hs)
    intro u v hu hv
    have hu' : b u = 3 := by
      have hh := neg_eq_iff_eq_neg.mp hu
      convert hh using 1 <;> decide
    have hv' : b v = 2 := by
      have hh := neg_eq_iff_eq_neg.mp hv
      convert hh using 1 <;> decide
    exact (hc v u hv' hu').symm
  · exact h.no_six_with_complete45 hG hs hc

private theorem six_index_pattern :
    ∀ p : Fin 7 → Bool, (Finset.univ.filter (fun i => p i = true)).card = 6 →
      ∃ r, ∀ i, p i = true ↔ i ≠ r := by decide +kernel

/-- The complete six-bag branch of Appendix A.1, with no labeling assumption. -/
theorem occupied_count_ne_six (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N)) : (occupiedIndices b N).card ≠ 6 := by
  classical
  intro hcount
  let p : Fin 7 → Bool := fun i => decide (OccupiedBag b N i)
  have hcard : (Finset.univ.filter (fun i => p i = true)).card = 6 := by
    simpa [p,occupiedIndices] using hcount
  obtain ⟨r, hr⟩ := six_index_pattern p hcard
  have hs : ∀ i, OccupiedBag b N i ↔ i ≠ r := by simpa [p] using hr
  apply (h.rotate r).no_six_support hG
  intro i
  constructor
  · rintro ⟨v,hv,hNv⟩ hi
    have hh := (hs (b v)).mp ⟨v,rfl,hNv⟩
    exact hh (sub_eq_zero.mp (hi ▸ hv))
  · intro hi
    have hne : i+r ≠ r := by
      intro he
      apply hi
      exact add_right_cancel (show i+r = 0+r by simpa using he)
    obtain ⟨v,hv,hNv⟩ := (hs (i+r)).mpr hne
    exact ⟨v,by simp [hv],hNv⟩

end FullHeptagram
end TwoP3
