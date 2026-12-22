import TwoP3Formal.HeptagramAttachments

/-! # The two five-bag attachment patterns -/

namespace TwoP3
open SimpleGraph
namespace FullHeptagram
variable {V : Type*} {G : SimpleGraph V} {b : V → Fin 7} {N : V → Prop}

private def FiveShapeA (i : Fin 7) : Prop := i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6
private def FiveShapeB (i : Fin 7) : Prop := i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6
private instance (i : Fin 7) : Decidable (FiveShapeA i) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))
private instance (i : Fin 7) : Decidable (FiveShapeB i) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

private theorem no_five_shapeA (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀ i, OccupiedBag b N i ↔ FiveShapeA i) : False := by
  classical
  have hmiss (z : V) (hz : b z = 4 ∨ b z = 5) : ¬N z := by
    intro hh
    rcases hz with hz | hz
    · exact (by simpa [FiveShapeA] using (hs 4).mp ⟨z,hz,hh⟩)
    · exact (by simpa [FiveShapeA] using (hs 5).mp ⟨z,hz,hh⟩)
  obtain ⟨u,hu,hNu⟩ := (hs 1).mpr (by decide)
  have hto2 : ∃ a, b a = 2 ∧ N a ∧ G.Adj u a := by
    by_contra hh
    have hno (a : V) (ha : b a = 2) (hNa : N a) : ¬G.Adj u a := fun he => hh ⟨a,ha,hNa,he⟩
    obtain ⟨a,ha,hNa⟩ := (hs 2).mpr (by decide)
    obtain ⟨m,hm,hum⟩ := (h.linked_consecutive 1).1 u hu
    have hNm : ¬N m := fun hn => hno m hm hn hum
    have hc34 : BagsComplete G b 3 4 := (h.complete_consecutive_or_two_later 1).resolve_left
      (fun hc => hno a ha hNa (hc u a hu ha))
    have hc24 := h.complete_two_of_complete_right 2 hc34
    obtain ⟨w,hw⟩ := h.bag_surjective 4
    exact VertexExtension.no_neighbor_path3 hG.2 u m w a hNu hNa hNm (hmiss w (Or.inl hw))
      hum (hc24 m w hm hw) (hc24 a w ha hw).symm
      (h.nonadjacent_of_opposite _ _ (by rw [hu,hw]; decide)) (hno a ha hNa)
      (h.same_bag_nonadjacent _ _ (by rw [hm,ha]; decide))
  have hto6 : ∃ c, b c = 6 ∧ N c ∧ G.Adj u c := by
    by_contra hh
    have hno (c : V) (hc : b c = 6) (hNc : N c) : ¬G.Adj u c := fun he => hh ⟨c,hc,hNc,he⟩
    obtain ⟨c,hc,hNc⟩ := (hs 6).mpr (by decide)
    obtain ⟨m,hm,hmu⟩ := (h.linked_distance_two 6).2 u hu
    have hNm : ¬N m := fun hn => hno m hm hn hmu.symm
    have hc56 : BagsComplete G b 5 6 := h.complete_transfer 1 6 5 6
      (fun hc' => hno c hc hNc (hc' u c hu hc)) (by decide)
    obtain ⟨w,hw⟩ := h.bag_surjective 5
    exact VertexExtension.no_neighbor_path3 hG.2 u m w c hNu hNc hNm (hmiss w (Or.inr hw))
      hmu.symm (hc56 w m hw hm).symm (hc56 w c hw hc)
      (h.nonadjacent_of_opposite _ _ (by rw [hu,hw]; decide)) (hno c hc hNc)
      (h.same_bag_nonadjacent _ _ (by rw [hm,hc]))
  obtain ⟨a,ha,hNa,hua⟩ := hto2
  obtain ⟨c,hc,hNc,huc⟩ := hto6
  have hto3 : ∃ d, b d = 3 ∧ N d ∧ G.Adj a d := by
    by_contra hh
    have hno (d : V) (hd : b d = 3) (hNd : N d) : ¬G.Adj a d := fun he => hh ⟨d,hd,hNd,he⟩
    obtain ⟨m,hm,ham⟩ := (h.linked_consecutive 2).1 a ha
    have hNm : ¬N m := fun hn => hno m hm hn ham
    obtain ⟨w,hw,hcw,hmw⟩ := h.common_neighbor 1 5 (by decide) c m hc hm
    exact VertexExtension.no_neighbor_path3 hG.2 a m w c hNa hNc hNm (hmiss w (Or.inr hw))
      ham hmw hcw.symm
      (h.nonadjacent_of_opposite _ _ (by rw [ha,hw]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [ha,hc]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [hm,hc]; decide))
  obtain ⟨d,hd,hNd,had⟩ := hto3
  obtain ⟨w,hw,hcw,hdw⟩ := h.common_neighbor 1 4 (by decide) c d hc hd
  have hNw := hmiss w (Or.inl hw)
  have hud := h.close_triangle 1 u a d hu ha hd hua had
  have haw := h.close_triangle 2 a d w ha hd hw had hdw
  apply hG.no_co2P3 (some a) (some c) (some d) (some u) (some w) none
  · exact had
  · exact hNu
  · exact hua.symm
  · exact haw
  · exact hNa
  · exact huc.symm
  · exact hcw
  · exact hNc
  · exact hud.symm
  · exact hdw
  · exact hNd
  · exact h.nonadjacent_of_opposite _ _ (by rw [ha,hc]; decide)
  · exact h.nonadjacent_of_opposite _ _ (by rw [hc,hd]; decide)
  · exact h.nonadjacent_of_opposite _ _ (by rw [hu,hw]; decide)
  · exact hNw

private theorem reflect_shapeB
    (hs : ∀ i, OccupiedBag b N i ↔ FiveShapeB i) :
    ∀ i, OccupiedBag (fun v => -b v) N i ↔ FiveShapeB i := by
  have hneg : ∀ i : Fin 7, FiveShapeB (-i) ↔ FiveShapeB i := by decide
  intro i
  constructor
  · rintro ⟨v,hv,hNv⟩
    exact (hneg i).mp ((hs (-i)).mp ⟨v,neg_eq_iff_eq_neg.mp hv,hNv⟩)
  · intro hi
    obtain ⟨v,hv,hNv⟩ := (hs (-i)).mpr ((hneg i).mpr hi)
    exact ⟨v,by simp [hv],hNv⟩

private theorem shapeB_no_triangle_complete (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀ i, OccupiedBag b N i ↔ FiveShapeB i)
    (h46 : BagsComplete G b 4 6)
    (a n r : V) (ha : b a = 0) (hNa : N a) (hn : b n = 1) (hNn : N n)
    (hr : b r = 6) (hNr : N r) (han : G.Adj a n) (har : G.Adj a r) : False := by
  obtain ⟨c,hc,hNc⟩ := (hs 4).mpr (by decide)
  obtain ⟨w,hw,hcw,hnw⟩ := h.common_neighbor 6 2 (by decide) c n hc hn
  have hNw : ¬N w := by
    intro hh
    have hh' := (hs 2).mp ⟨w,hw,hh⟩
    simpa [FiveShapeB] using hh'
  have hrn := h.close_triangle 6 r a n hr ha hn har.symm han
  have haw := h.close_triangle 0 a n w ha hn hw han hnw
  apply hG.no_co2P3 (some a) (some c) (some n) (some r) (some w) none
  · exact han
  · exact hNr
  · exact har
  · exact haw
  · exact hNa
  · exact h46 c r hc hr
  · exact hcw
  · exact hNc
  · exact hrn.symm
  · exact hnw
  · exact hNn
  · exact h.nonadjacent_of_opposite _ _ (by rw [ha,hc]; decide)
  · exact h.nonadjacent_of_opposite _ _ (by rw [hc,hn]; decide)
  · exact h.nonadjacent_of_opposite _ _ (by rw [hr,hw]; decide)
  · exact hNw

private theorem shapeB_no_triangle (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀ i, OccupiedBag b N i ↔ FiveShapeB i)
    (a n r : V) (ha : b a = 0) (hNa : N a) (hn : b n = 1) (hNn : N n)
    (hr : b r = 6) (hNr : N r) (han : G.Adj a n) (har : G.Adj a r) : False := by
  classical
  by_cases h46 : BagsComplete G b 4 6
  · exact h.shapeB_no_triangle_complete hG hs h46 a n r ha hNa hn hNn hr hNr han har
  · have h13 := h.complete_transfer 4 6 1 3 h46 (by decide)
    have hr46 : BagsComplete G (fun v => -b v) 4 6 := by
      intro u v hu hv
      have hu' : b u = 3 := by
        have he := neg_eq_iff_eq_neg.mp hu
        convert he using 1 <;> decide
      have hv' : b v = 1 := by
        have he := neg_eq_iff_eq_neg.mp hv
        convert he using 1 <;> decide
      exact (h13 v u hv' hu').symm
    exact h.reflect.shapeB_no_triangle_complete hG (reflect_shapeB hs) hr46 a r n
      (by rw [ha]; decide) hNa (by rw [hr]; decide) hNr (by rw [hn]; decide) hNn har han

private theorem forced_zero (h : FullHeptagram G b)
    (h12 : BagsComplete G b 1 2) (h23 : BagsComplete G b 2 3)
    (h45 : BagsComplete G b 4 5) (h56 : BagsComplete G b 5 6)
    (u v : V) (hf : ForcedComplete 0 (b u) (b v)) : G.Adj u v := by
  have hd : ∀ j : Fin 7, j ≠ 0 → BagsComplete G b (j-1) (j+1) := by
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact h.complete_two_of_complete_right 0 h12
    · exact h.complete_two_of_complete_left 1 h12
    · exact h.complete_two_of_complete_left 2 h23
    · exact h.complete_two_of_complete_right 3 h45
    · exact h.complete_two_of_complete_left 4 h45
    · exact h.complete_two_of_complete_left 5 h56
  have hc : ∀ j : Fin 7, (j = 0-3 ∨ j = 0-2 ∨ j = 0+1 ∨ j = 0+2) →
      BagsComplete G b j (j+1) := by
    intro j hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact h45
    · exact h56
    · exact h12
    · exact h23
  exact forced_complete hd hc hf u v rfl rfl


/-- The eleven actual witness vertices in Appendix A.1 induce `T11`.
All 121 adjacency comparisons and injectivity are checked below. -/
private theorem eleven_witness_is_T11 (h : FullHeptagram G b)
    (h12 : BagsComplete G b 1 2) (h23 : BagsComplete G b 2 3)
    (h45 : BagsComplete G b 4 5) (h56 : BagsComplete G b 5 6)
    (w2 m6 n6 n3 np0 n0 n4 n1 m1 w5 : V)
    (hw2 : b w2 = 2) (hNw2 : ¬N w2)
    (hm6 : b m6 = 6) (hNm6 : ¬N m6)
    (hn6 : b n6 = 6) (hNn6 : N n6)
    (hn3 : b n3 = 3) (hNn3 : N n3)
    (hnp0 : b np0 = 0) (hNnp0 : N np0)
    (hn0 : b n0 = 0) (hNn0 : N n0)
    (hn4 : b n4 = 4) (hNn4 : N n4)
    (hn1 : b n1 = 1) (hNn1 : N n1)
    (hm1 : b m1 = 1) (hNm1 : ¬N m1)
    (hw5 : b w5 = 5) (hNw5 : ¬N w5)
    (he_n0_n1 : ¬G.Adj n0 n1)
    (he_n0_m1 : G.Adj n0 m1)
    (he_np0_n1 : G.Adj np0 n1)
    (he_np0_m1 : G.Adj np0 m1)
    (he_n0_n6 : G.Adj n0 n6)
    (he_n0_m6 : G.Adj n0 m6)
    (he_np0_n6 : ¬G.Adj np0 n6)
    (he_np0_m6 : G.Adj np0 m6)
    (he_n1_n6 : G.Adj n1 n6)
    (he_n1_m6 : G.Adj n1 m6)
    (he_m1_n6 : G.Adj m1 n6)
    (he_m1_m6 : G.Adj m1 m6)
    (he_n3_n4 : G.Adj n3 n4)
    : Nonempty (T11 ↪g VertexExtension G N) := by
  have hpair_0_1 : ¬G.Adj w2 m6 := h.nonadjacent_of_opposite _ _ (by rw [hw2,hm6]; decide)
  have hpair_0_2 : ¬G.Adj w2 n6 := h.nonadjacent_of_opposite _ _ (by rw [hw2,hn6]; decide)
  have hpair_0_3 : G.Adj w2 n3 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hw2,hn3]; decide)
  have hpair_0_4 : G.Adj w2 np0 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hw2,hnp0]; decide)
  have hpair_0_5 : G.Adj w2 n0 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hw2,hn0]; decide)
  have hpair_0_6 : G.Adj w2 n4 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hw2,hn4]; decide)
  have hpair_0_7 : G.Adj w2 n1 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hw2,hn1]; decide)
  have hpair_0_8 : G.Adj w2 m1 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hw2,hm1]; decide)
  have hpair_0_9 : ¬G.Adj w2 w5 := h.nonadjacent_of_opposite _ _ (by rw [hw2,hw5]; decide)
  have hpair_1_2 : ¬G.Adj m6 n6 := h.same_bag_nonadjacent _ _ (by rw [hm6,hn6])
  have hpair_1_3 : ¬G.Adj m6 n3 := h.nonadjacent_of_opposite _ _ (by rw [hm6,hn3]; decide)
  have hpair_1_6 : G.Adj m6 n4 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hm6,hn4]; decide)
  have hpair_1_9 : G.Adj m6 w5 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hm6,hw5]; decide)
  have hpair_2_3 : ¬G.Adj n6 n3 := h.nonadjacent_of_opposite _ _ (by rw [hn6,hn3]; decide)
  have hpair_2_6 : G.Adj n6 n4 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hn6,hn4]; decide)
  have hpair_2_9 : G.Adj n6 w5 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hn6,hw5]; decide)
  have hpair_3_4 : ¬G.Adj n3 np0 := h.nonadjacent_of_opposite _ _ (by rw [hn3,hnp0]; decide)
  have hpair_3_5 : ¬G.Adj n3 n0 := h.nonadjacent_of_opposite _ _ (by rw [hn3,hn0]; decide)
  have hpair_3_7 : G.Adj n3 n1 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hn3,hn1]; decide)
  have hpair_3_8 : G.Adj n3 m1 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hn3,hm1]; decide)
  have hpair_3_9 : G.Adj n3 w5 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hn3,hw5]; decide)
  have hpair_4_5 : ¬G.Adj np0 n0 := h.same_bag_nonadjacent _ _ (by rw [hnp0,hn0])
  have hpair_4_6 : ¬G.Adj np0 n4 := h.nonadjacent_of_opposite _ _ (by rw [hnp0,hn4]; decide)
  have hpair_4_9 : G.Adj np0 w5 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hnp0,hw5]; decide)
  have hpair_5_6 : ¬G.Adj n0 n4 := h.nonadjacent_of_opposite _ _ (by rw [hn0,hn4]; decide)
  have hpair_5_9 : G.Adj n0 w5 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hn0,hw5]; decide)
  have hpair_6_7 : ¬G.Adj n4 n1 := h.nonadjacent_of_opposite _ _ (by rw [hn4,hn1]; decide)
  have hpair_6_8 : ¬G.Adj n4 m1 := h.nonadjacent_of_opposite _ _ (by rw [hn4,hm1]; decide)
  have hpair_6_9 : G.Adj n4 w5 := h.forced_zero h12 h23 h45 h56 _ _ (by rw [hn4,hw5]; decide)
  have hpair_7_8 : ¬G.Adj n1 m1 := h.same_bag_nonadjacent _ _ (by rw [hn1,hm1])
  have hpair_7_9 : ¬G.Adj n1 w5 := h.nonadjacent_of_opposite _ _ (by rw [hn1,hw5]; decide)
  have hpair_8_9 : ¬G.Adj m1 w5 := h.nonadjacent_of_opposite _ _ (by rw [hm1,hw5]; decide)
  let f : Fin 11 → Option V := ![none,some w2,some m6,some n6,some n3,some np0,some n0,some n4,some n1,some m1,some w5]
  have hrel : ∀ i j, (VertexExtension G N).Adj (f i) (f j) ↔ T11.Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp [f,VertexExtension,T11]
    · norm_num [f,VertexExtension,T11] <;> exact hNw2
    · norm_num [f,VertexExtension,T11] <;> exact hNm6
    · norm_num [f,VertexExtension,T11] <;> exact hNn6
    · norm_num [f,VertexExtension,T11] <;> exact hNn3
    · norm_num [f,VertexExtension,T11] <;> exact hNnp0
    · norm_num [f,VertexExtension,T11] <;> exact hNn0
    · norm_num [f,VertexExtension,T11] <;> exact hNn4
    · norm_num [f,VertexExtension,T11] <;> exact hNn1
    · norm_num [f,VertexExtension,T11] <;> exact hNm1
    · norm_num [f,VertexExtension,T11] <;> exact hNw5
    · norm_num [f,VertexExtension,T11] <;> exact hNw2
    · simp [f,VertexExtension,T11]
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_1
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_2
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_3
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_4
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_5
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_6
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_7
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_8
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_9
    · norm_num [f,VertexExtension,T11] <;> exact hNm6
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_0_1 he.symm)
    · simp [f,VertexExtension,T11]
    · norm_num [f,VertexExtension,T11] <;> exact hpair_1_2
    · norm_num [f,VertexExtension,T11] <;> exact hpair_1_3
    · norm_num [f,VertexExtension,T11] <;> exact he_np0_m6.symm
    · norm_num [f,VertexExtension,T11] <;> exact he_n0_m6.symm
    · norm_num [f,VertexExtension,T11] <;> exact hpair_1_6
    · norm_num [f,VertexExtension,T11] <;> exact he_n1_m6.symm
    · norm_num [f,VertexExtension,T11] <;> exact he_m1_m6.symm
    · norm_num [f,VertexExtension,T11] <;> exact hpair_1_9
    · norm_num [f,VertexExtension,T11] <;> exact hNn6
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_0_2 he.symm)
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_1_2 he.symm)
    · simp [f,VertexExtension,T11]
    · norm_num [f,VertexExtension,T11] <;> exact hpair_2_3
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => he_np0_n6 he.symm)
    · norm_num [f,VertexExtension,T11] <;> exact he_n0_n6.symm
    · norm_num [f,VertexExtension,T11] <;> exact hpair_2_6
    · norm_num [f,VertexExtension,T11] <;> exact he_n1_n6.symm
    · norm_num [f,VertexExtension,T11] <;> exact he_m1_n6.symm
    · norm_num [f,VertexExtension,T11] <;> exact hpair_2_9
    · norm_num [f,VertexExtension,T11] <;> exact hNn3
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_3.symm
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_1_3 he.symm)
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_2_3 he.symm)
    · simp [f,VertexExtension,T11]
    · norm_num [f,VertexExtension,T11] <;> exact hpair_3_4
    · norm_num [f,VertexExtension,T11] <;> exact hpair_3_5
    · norm_num [f,VertexExtension,T11] <;> exact he_n3_n4
    · norm_num [f,VertexExtension,T11] <;> exact hpair_3_7
    · norm_num [f,VertexExtension,T11] <;> exact hpair_3_8
    · norm_num [f,VertexExtension,T11] <;> exact hpair_3_9
    · norm_num [f,VertexExtension,T11] <;> exact hNnp0
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_4.symm
    · norm_num [f,VertexExtension,T11] <;> exact he_np0_m6
    · norm_num [f,VertexExtension,T11] <;> exact he_np0_n6
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_3_4 he.symm)
    · simp [f,VertexExtension,T11]
    · norm_num [f,VertexExtension,T11] <;> exact hpair_4_5
    · norm_num [f,VertexExtension,T11] <;> exact hpair_4_6
    · norm_num [f,VertexExtension,T11] <;> exact he_np0_n1
    · norm_num [f,VertexExtension,T11] <;> exact he_np0_m1
    · norm_num [f,VertexExtension,T11] <;> exact hpair_4_9
    · norm_num [f,VertexExtension,T11] <;> exact hNn0
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_5.symm
    · norm_num [f,VertexExtension,T11] <;> exact he_n0_m6
    · norm_num [f,VertexExtension,T11] <;> exact he_n0_n6
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_3_5 he.symm)
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_4_5 he.symm)
    · simp [f,VertexExtension,T11]
    · norm_num [f,VertexExtension,T11] <;> exact hpair_5_6
    · norm_num [f,VertexExtension,T11] <;> exact he_n0_n1
    · norm_num [f,VertexExtension,T11] <;> exact he_n0_m1
    · norm_num [f,VertexExtension,T11] <;> exact hpair_5_9
    · norm_num [f,VertexExtension,T11] <;> exact hNn4
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_6.symm
    · norm_num [f,VertexExtension,T11] <;> exact hpair_1_6.symm
    · norm_num [f,VertexExtension,T11] <;> exact hpair_2_6.symm
    · norm_num [f,VertexExtension,T11] <;> exact he_n3_n4.symm
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_4_6 he.symm)
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_5_6 he.symm)
    · simp [f,VertexExtension,T11]
    · norm_num [f,VertexExtension,T11] <;> exact hpair_6_7
    · norm_num [f,VertexExtension,T11] <;> exact hpair_6_8
    · norm_num [f,VertexExtension,T11] <;> exact hpair_6_9
    · norm_num [f,VertexExtension,T11] <;> exact hNn1
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_7.symm
    · norm_num [f,VertexExtension,T11] <;> exact he_n1_m6
    · norm_num [f,VertexExtension,T11] <;> exact he_n1_n6
    · norm_num [f,VertexExtension,T11] <;> exact hpair_3_7.symm
    · norm_num [f,VertexExtension,T11] <;> exact he_np0_n1.symm
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => he_n0_n1 he.symm)
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_6_7 he.symm)
    · simp [f,VertexExtension,T11]
    · norm_num [f,VertexExtension,T11] <;> exact hpair_7_8
    · norm_num [f,VertexExtension,T11] <;> exact hpair_7_9
    · norm_num [f,VertexExtension,T11] <;> exact hNm1
    · norm_num [f,VertexExtension,T11] <;> exact hpair_0_8.symm
    · norm_num [f,VertexExtension,T11] <;> exact he_m1_m6
    · norm_num [f,VertexExtension,T11] <;> exact he_m1_n6
    · norm_num [f,VertexExtension,T11] <;> exact hpair_3_8.symm
    · norm_num [f,VertexExtension,T11] <;> exact he_np0_m1.symm
    · norm_num [f,VertexExtension,T11] <;> exact he_n0_m1.symm
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_6_8 he.symm)
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_7_8 he.symm)
    · simp [f,VertexExtension,T11]
    · norm_num [f,VertexExtension,T11] <;> exact hpair_8_9
    · norm_num [f,VertexExtension,T11] <;> exact hNw5
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_0_9 he.symm)
    · norm_num [f,VertexExtension,T11] <;> exact hpair_1_9.symm
    · norm_num [f,VertexExtension,T11] <;> exact hpair_2_9.symm
    · norm_num [f,VertexExtension,T11] <;> exact hpair_3_9.symm
    · norm_num [f,VertexExtension,T11] <;> exact hpair_4_9.symm
    · norm_num [f,VertexExtension,T11] <;> exact hpair_5_9.symm
    · norm_num [f,VertexExtension,T11] <;> exact hpair_6_9.symm
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_7_9 he.symm)
    · norm_num [f,VertexExtension,T11] <;> exact (fun he => hpair_8_9 he.symm)
    · simp [f,VertexExtension,T11]
  have htwins : ∀ i j : Fin 11, (∀ k, T11.Adj i k ↔ T11.Adj j k) → i = j := by decide
  have hinj : Function.Injective f := by
    intro i j hij
    apply htwins i j
    intro k
    rw [← hrel i k, ← hrel j k, hij]
  exact ⟨{ toFun := f, inj' := hinj, map_rel_iff' := hrel _ _ }⟩


private theorem shapeB_t11_from_anticomplete (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀ i, OccupiedBag b N i ↔ FiveShapeB i)
    (n0 : V) (hn0 : b n0 = 0) (hNn0 : N n0)
    (hanti : ∀ n, b n = 1 → N n → ¬G.Adj n0 n) :
    Nonempty (T11 ↪g VertexExtension G N) := by
  classical
  have hmiss (w : V) (hw : b w = 2 ∨ b w = 5) : ¬N w := by
    intro hh
    rcases hw with hw | hw
    · have hh' := (hs 2).mp ⟨w,hw,hh⟩
      simpa [FiveShapeB] using hh'
    · have hh' := (hs 5).mp ⟨w,hw,hh⟩
      simpa [FiveShapeB] using hh'
  obtain ⟨n1,hn1,hNn1⟩ := (hs 1).mpr (by decide)
  obtain ⟨n6,hn6,hNn6⟩ := (hs 6).mpr (by decide)
  have hn01 : ¬BagsComplete G b 0 1 := fun hh => hanti n1 hn1 hNn1 (hh n0 n1 hn0 hn1)
  have h23 : BagsComplete G b 2 3 := (h.complete_consecutive_or_two_later 0).resolve_left hn01
  have h56 : BagsComplete G b 5 6 := (h.complete_consecutive_or_two_later 5).resolve_right hn01
  obtain ⟨w2,hw2⟩ := h.bag_surjective 2
  obtain ⟨w5,hw5⟩ := h.bag_surjective 5
  have hNw2 := hmiss w2 (Or.inl hw2)
  have hNw5 := hmiss w5 (Or.inr hw5)
  have h50 : BagsComplete G b 5 0 := h.complete_two_of_complete_left 5 h56
  have misses0 (n m : V) (hn : b n = 1) (hNn : N n) (hm : b m = 0) (hNm : ¬N m) :
      ¬G.Adj n m := by
    intro hnm
    exact VertexExtension.no_neighbor_path3 hG.2 n m w5 n0 hNn hNn0 hNm hNw5
      hnm (h50 w5 m hw5 hm).symm (h50 w5 n0 hw5 hn0)
      (h.nonadjacent_of_opposite _ _ (by rw [hn,hw5]; decide))
      (fun hh => hanti n hn hNn hh.symm)
      (h.same_bag_nonadjacent _ _ (by rw [hm,hn0]))
  obtain ⟨np0,hnp0,hnp01⟩ := (h.linked_consecutive 0).2 n1 hn1
  have hNnp0 : N np0 := by
    by_contra hh
    exact misses0 n1 np0 hn1 hNn1 hnp0 hh hnp01.symm
  have hanti6 (n : V) (hn : b n = 6) (hNn : N n) : ¬G.Adj np0 n := by
    intro hh
    exact h.shapeB_no_triangle hG hs np0 n1 n hnp0 hNnp0 hn1 hNn1 hn hNn hnp01 hh
  have hn60 : ¬BagsComplete G b 6 0 := fun hh => hanti6 n6 hn6 hNn6 (hh n6 np0 hn6 hnp0).symm
  have h12 : BagsComplete G b 1 2 := (h.complete_consecutive_or_two_later 6).resolve_left hn60
  have h45 : BagsComplete G b 4 5 := (h.complete_consecutive_or_two_later 4).resolve_right hn60
  obtain ⟨m1,hm1,hn0m1⟩ := (h.linked_consecutive 0).1 n0 hn0
  have hNm1 : ¬N m1 := fun hh => hanti m1 hm1 hh hn0m1
  obtain ⟨m6,hm6,hm6np0⟩ := (h.linked_consecutive 6).2 np0 hnp0
  have hNm6 : ¬N m6 := fun hh => hanti6 m6 hm6 hh hm6np0.symm
  obtain ⟨n3,hn3,hNn3⟩ := (hs 3).mpr (by decide)
  have hto4 : ∃ n4, b n4 = 4 ∧ N n4 ∧ G.Adj n3 n4 := by
    by_contra hh
    have hno (v : V) (hv : b v = 4) (hNv : N v) : ¬G.Adj n3 v := fun he => hh ⟨v,hv,hNv,he⟩
    obtain ⟨n4,hn4,hNn4⟩ := (hs 4).mpr (by decide)
    obtain ⟨m4,hm4,hn3m4⟩ := (h.linked_consecutive 3).1 n3 hn3
    have hNm4 : ¬N m4 := fun hh' => hno m4 hm4 hh' hn3m4
    have h46 : BagsComplete G b 4 6 := h.complete_two_of_complete_right 4 h56
    exact VertexExtension.no_neighbor_path3 hG.2 n3 m4 m6 n4 hNn3 hNn4 hNm4 hNm6
      hn3m4 (h46 m4 m6 hm4 hm6) (h46 n4 m6 hn4 hm6).symm
      (h.nonadjacent_of_opposite _ _ (by rw [hn3,hm6]; decide)) (hno n4 hn4 hNn4)
      (h.same_bag_nonadjacent _ _ (by rw [hm4,hn4]; decide))
  obtain ⟨n4,hn4,hNn4,hn3n4⟩ := hto4
  have hm6n1 := h.close_triangle 6 m6 np0 n1 hm6 hnp0 hn1 hm6np0 hnp01
  have hn1n6 : G.Adj n1 n6 := by
    by_contra hh
    exact VertexExtension.no_neighbor_path3 hG.2 n1 m6 w5 n6 hNn1 hNn6 hNm6 hNw5
      hm6n1.symm (h56 w5 m6 hw5 hm6).symm (h56 w5 n6 hw5 hn6)
      (h.nonadjacent_of_opposite _ _ (by rw [hn1,hw5]; decide)) hh
      (h.same_bag_nonadjacent _ _ (by rw [hm6,hn6]))
  have hn0n6 : G.Adj n0 n6 := by
    by_contra hh
    exact h.miss_triangle 6 n6 n0 n1 hn6 hn0 hn1
      (fun he => hh he.symm) (hanti n1 hn1 hNn1) hn1n6.symm
  have hn6m1 := h.close_triangle 6 n6 n0 m1 hn6 hn0 hm1 hn0n6.symm hn0m1
  have hnp0m1 : G.Adj np0 m1 := by
    by_contra hh
    exact h.miss_triangle 6 n6 np0 m1 hn6 hnp0 hm1
      (fun he => hanti6 n6 hn6 hNn6 he.symm) hh hn6m1
  have hn0m6 : G.Adj n0 m6 := by
    by_contra hh
    exact h.miss_triangle 6 m6 n0 n1 hm6 hn0 hn1
      (fun he => hh he.symm) (hanti n1 hn1 hNn1) hm6n1
  have hm6m1 := h.close_triangle 6 m6 n0 m1 hm6 hn0 hm1 hn0m6.symm hn0m1
  exact h.eleven_witness_is_T11 h12 h23 h45 h56
    w2 m6 n6 n3 np0 n0 n4 n1 m1 w5
    hw2 hNw2 hm6 hNm6 hn6 hNn6 hn3 hNn3 hnp0 hNnp0 hn0 hNn0
    hn4 hNn4 hn1 hNn1 hm1 hNm1 hw5 hNw5
    (hanti n1 hn1 hNn1) hn0m1 hnp01 hnp0m1 hn0n6 hn0m6
    (hanti6 n6 hn6 hNn6) hm6np0.symm hn1n6 hm6n1.symm hn6m1.symm hm6m1.symm hn3n4


private theorem shapeB_contains_T11 (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀ i, OccupiedBag b N i ↔ FiveShapeB i) : Nonempty (T11 ↪g VertexExtension G N) := by
  classical
  obtain ⟨a,ha,hNa⟩ := (hs 0).mpr (by decide)
  by_cases he : ∃ n, b n = 1 ∧ N n ∧ G.Adj a n
  · obtain ⟨n,hn,hNn,han⟩ := he
    apply h.reflect.shapeB_t11_from_anticomplete hG (reflect_shapeB hs) a
      (by rw [ha]; decide) hNa
    intro r hr hNr har
    have hr' : b r = 6 := by
      have hh := neg_eq_iff_eq_neg.mp hr
      convert hh using 1 <;> decide
    exact h.shapeB_no_triangle hG hs a n r ha hNa hn hNn hr' hNr han har
  · apply h.shapeB_t11_from_anticomplete hG hs a ha hNa
    intro n hn hNn han
    exact he ⟨n,hn,hNn,han⟩

private theorem five_index_pattern :
    ∀ p : Fin 7 → Bool, (Finset.univ.filter (fun i => p i = true)).card = 5 →
      (∀ i, p (i-2) = true → p (i+2) = true → p (i-1) = true ∨ p (i+1) = true) →
      ∃ r, (∀ i, p (i+r) = true ↔ FiveShapeA i) ∨
        (∀ i, p (i+r) = true ↔ FiveShapeB i) := by decide +kernel

/-- The complete five-bag branch of Appendix A.1.  The second possible pattern
constructs an actual induced `T11`, rather than assuming that it exists. -/
theorem occupied_count_ne_five (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hT : ¬Nonempty (T11 ↪g VertexExtension G N)) : (occupiedIndices b N).card ≠ 5 := by
  classical
  intro hcount
  let p : Fin 7 → Bool := fun i => decide (OccupiedBag b N i)
  have hcard : (Finset.univ.filter (fun i => p i = true)).card = 5 := by
    simpa [p,occupiedIndices] using hcount
  have hbetween : ∀ i, p (i-2) = true → p (i+2) = true → p (i-1) = true ∨ p (i+1) = true := by
    simpa [p] using h.occupied_between_opposite hG.2
  obtain ⟨r,hr⟩ := five_index_pattern p hcard hbetween
  have hrot (i : Fin 7) : OccupiedBag (fun v => b v-r) N i ↔ OccupiedBag b N (i+r) := by
    constructor
    · rintro ⟨v,hv,hNv⟩
      exact ⟨v,sub_eq_iff_eq_add.mp hv,hNv⟩
    · rintro ⟨v,hv,hNv⟩
      exact ⟨v,by simp [hv],hNv⟩
  rcases hr with hr | hr
  · apply (h.rotate r).no_five_shapeA hG
    intro i
    exact (hrot i).trans (by simpa [p] using hr i)
  · apply hT
    apply (h.rotate r).shapeB_contains_T11 hG
    intro i
    exact (hrot i).trans (by simpa [p] using hr i)

end FullHeptagram
end TwoP3
