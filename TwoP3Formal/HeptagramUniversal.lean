import TwoP3Formal.HeptagramAttachments

/-! # A vertex meeting all seven bags is universal

This proves the seven-bag branch of Appendix A.1 for arbitrary bags.  Each
six-vertex contradiction below constructs the exact forbidden induced graph.
-/
namespace TwoP3
open SimpleGraph
namespace FullHeptagram
variable {V : Type*} {G : SimpleGraph V} {b : V → Fin 7} {N : V → Prop}

private theorem universal_certificate_center_left
    (h : FullHeptagram G b) (hcore : NormalizedHeptagramCore G b)
    (hG : Admissible (VertexExtension G N))
    (m n a c d : V)
    (hm : b m = 1) (hNm : ¬N m)
    (hn : b n = 0) (hNn : N n)
    (ha : b a = 3) (hNa : N a)
    (hc : b c = 5) (hNc : N c)
    (hd : b d = 6) (hNd : N d)
    (he_mn : G.Adj m n)
    : False := by
  apply hG.no_co2P3 (some n) (some a) (some d) (some c) (some m) none
  · exact hcore.forced_adjacent n d (by rw [hn,hd]; decide)
  · exact hNc
  · exact hcore.forced_adjacent n c (by rw [hn,hc]; decide)
  · exact he_mn.symm
  · exact hNn
  · exact hcore.forced_adjacent a c (by rw [ha,hc]; decide)
  · exact hcore.forced_adjacent a m (by rw [ha,hm]; decide)
  · exact hNa
  · exact hcore.forced_adjacent d c (by rw [hd,hc]; decide)
  · exact hcore.forced_adjacent d m (by rw [hd,hm]; decide)
  · exact hNd
  · exact h.nonadjacent_of_opposite n a (by rw [hn,ha]; decide)
  · exact h.nonadjacent_of_opposite a d (by rw [ha,hd]; decide)
  · exact h.nonadjacent_of_opposite c m (by rw [hc,hm]; decide)
  · exact hNm

private theorem universal_certificate_center_right
    (h : FullHeptagram G b) (hcore : NormalizedHeptagramCore G b)
    (hG : Admissible (VertexExtension G N))
    (m n a c d : V)
    (hm : b m = 1) (hNm : ¬N m)
    (hn : b n = 2) (hNn : N n)
    (ha : b a = 6) (hNa : N a)
    (hc : b c = 4) (hNc : N c)
    (hd : b d = 3) (hNd : N d)
    (he_mn : G.Adj m n)
    : False := by
  apply hG.no_co2P3 (some n) (some a) (some d) (some c) (some m) none
  · exact hcore.forced_adjacent n d (by rw [hn,hd]; decide)
  · exact hNc
  · exact hcore.forced_adjacent n c (by rw [hn,hc]; decide)
  · exact he_mn.symm
  · exact hNn
  · exact hcore.forced_adjacent a c (by rw [ha,hc]; decide)
  · exact hcore.forced_adjacent a m (by rw [ha,hm]; decide)
  · exact hNa
  · exact hcore.forced_adjacent d c (by rw [hd,hc]; decide)
  · exact hcore.forced_adjacent d m (by rw [hd,hm]; decide)
  · exact hNd
  · exact h.nonadjacent_of_opposite n a (by rw [hn,ha]; decide)
  · exact h.nonadjacent_of_opposite a d (by rw [ha,hd]; decide)
  · exact h.nonadjacent_of_opposite c m (by rw [hc,hm]; decide)
  · exact hNm

private theorem universal_certificate_left_pair
    (h : FullHeptagram G b) (hcore : NormalizedHeptagramCore G b)
    (hG : Admissible (VertexExtension G N))
    (m n a c d : V)
    (hm : b m = 0) (hNm : ¬N m)
    (hn : b n = 2) (hNn : N n)
    (ha : b a = 4) (hNa : N a)
    (hc : b c = 5) (hNc : N c)
    (hd : b d = 6) (hNd : N d)
    (he_mn : G.Adj m n)
    (he_ac : G.Adj a c)
    : False := by
  apply hG.no_co2P3 (some a) (some m) none (some c) (some n) (some d)
  · exact hNa
  · exact hcore.forced_adjacent c d (by rw [hc,hd]; decide)
  · exact he_ac
  · exact hcore.forced_adjacent a n (by rw [ha,hn]; decide)
  · exact hcore.forced_adjacent a d (by rw [ha,hd]; decide)
  · exact hcore.forced_adjacent m c (by rw [hm,hc]; decide)
  · exact he_mn
  · exact hcore.forced_adjacent m d (by rw [hm,hd]; decide)
  · exact hNc
  · exact hNn
  · exact hNd
  · exact h.nonadjacent_of_opposite a m (by rw [ha,hm]; decide)
  · exact hNm
  · exact h.nonadjacent_of_opposite c n (by rw [hc,hn]; decide)
  · exact h.nonadjacent_of_opposite n d (by rw [hn,hd]; decide)

private theorem universal_certificate_right_pair
    (h : FullHeptagram G b) (hcore : NormalizedHeptagramCore G b)
    (hG : Admissible (VertexExtension G N))
    (m n a c d : V)
    (hm : b m = 2) (hNm : ¬N m)
    (hn : b n = 0) (hNn : N n)
    (ha : b a = 5) (hNa : N a)
    (hc : b c = 4) (hNc : N c)
    (hd : b d = 3) (hNd : N d)
    (he_mn : G.Adj m n)
    (he_ac : G.Adj a c)
    : False := by
  apply hG.no_co2P3 (some a) (some m) none (some c) (some n) (some d)
  · exact hNa
  · exact hcore.forced_adjacent c d (by rw [hc,hd]; decide)
  · exact he_ac
  · exact hcore.forced_adjacent a n (by rw [ha,hn]; decide)
  · exact hcore.forced_adjacent a d (by rw [ha,hd]; decide)
  · exact hcore.forced_adjacent m c (by rw [hm,hc]; decide)
  · exact he_mn
  · exact hcore.forced_adjacent m d (by rw [hm,hd]; decide)
  · exact hNc
  · exact hNn
  · exact hNd
  · exact h.nonadjacent_of_opposite a m (by rw [ha,hm]; decide)
  · exact hNm
  · exact h.nonadjacent_of_opposite c n (by rw [hc,hn]; decide)
  · exact h.nonadjacent_of_opposite n d (by rw [hn,hd]; decide)

private theorem universal_certificate_bag_three
    (h : FullHeptagram G b) (hcore : NormalizedHeptagramCore G b)
    (hG : Admissible (VertexExtension G N))
    (m a c d e : V)
    (hm : b m = 3) (hNm : ¬N m)
    (ha : b a = 1) (hNa : N a)
    (hc : b c = 2) (hNc : N c)
    (hd : b d = 5) (hNd : N d)
    (he : b e = 0) (hNe : N e)
    (he_ac : G.Adj a c)
    (he_ae : G.Adj a e)
    (he_ce : G.Adj c e)
    : False := by
  apply hG.no_co2P3 (some a) (some d) (some c) (some e) (some m) none
  · exact he_ac
  · exact hNe
  · exact he_ae
  · exact hcore.forced_adjacent a m (by rw [ha,hm]; decide)
  · exact hNa
  · exact hcore.forced_adjacent d e (by rw [hd,he]; decide)
  · exact hcore.forced_adjacent d m (by rw [hd,hm]; decide)
  · exact hNd
  · exact he_ce
  · exact hcore.forced_adjacent c m (by rw [hc,hm]; decide)
  · exact hNc
  · exact h.nonadjacent_of_opposite a d (by rw [ha,hd]; decide)
  · exact h.nonadjacent_of_opposite d c (by rw [hd,hc]; decide)
  · exact h.nonadjacent_of_opposite e m (by rw [he,hm]; decide)
  · exact hNm

private theorem universal_certificate_bag_six
    (h : FullHeptagram G b) (hcore : NormalizedHeptagramCore G b)
    (hG : Admissible (VertexExtension G N))
    (m a c d e : V)
    (hm : b m = 6) (hNm : ¬N m)
    (ha : b a = 1) (hNa : N a)
    (hc : b c = 0) (hNc : N c)
    (hd : b d = 4) (hNd : N d)
    (he : b e = 2) (hNe : N e)
    (he_ac : G.Adj a c)
    (he_ae : G.Adj a e)
    (he_ce : G.Adj c e)
    : False := by
  apply hG.no_co2P3 (some a) (some d) (some c) (some e) (some m) none
  · exact he_ac
  · exact hNe
  · exact he_ae
  · exact hcore.forced_adjacent a m (by rw [ha,hm]; decide)
  · exact hNa
  · exact hcore.forced_adjacent d e (by rw [hd,he]; decide)
  · exact hcore.forced_adjacent d m (by rw [hd,hm]; decide)
  · exact hNd
  · exact he_ce
  · exact hcore.forced_adjacent c m (by rw [hc,hm]; decide)
  · exact hNc
  · exact h.nonadjacent_of_opposite a d (by rw [ha,hd]; decide)
  · exact h.nonadjacent_of_opposite d c (by rw [hd,hc]; decide)
  · exact h.nonadjacent_of_opposite e m (by rw [he,hm]; decide)
  · exact hNm

private theorem universal_certificate_bag_five
    (h : FullHeptagram G b) (hcore : NormalizedHeptagramCore G b)
    (hG : Admissible (VertexExtension G N))
    (m a c d e : V)
    (hm : b m = 5) (hNm : ¬N m)
    (ha : b a = 1) (hNa : N a)
    (hc : b c = 3) (hNc : N c)
    (hd : b d = 6) (hNd : N d)
    (he : b e = 0) (hNe : N e)
    (he_ae : G.Adj a e)
    : False := by
  apply hG.no_co2P3 (some a) (some m) none (some d) (some c) (some e)
  · exact hNa
  · exact hcore.forced_adjacent d e (by rw [hd,he]; decide)
  · exact hcore.forced_adjacent a d (by rw [ha,hd]; decide)
  · exact hcore.forced_adjacent a c (by rw [ha,hc]; decide)
  · exact he_ae
  · exact hcore.forced_adjacent m d (by rw [hm,hd]; decide)
  · exact hcore.forced_adjacent m c (by rw [hm,hc]; decide)
  · exact hcore.forced_adjacent m e (by rw [hm,he]; decide)
  · exact hNd
  · exact hNc
  · exact hNe
  · exact h.nonadjacent_of_opposite a m (by rw [ha,hm]; decide)
  · exact hNm
  · exact h.nonadjacent_of_opposite d c (by rw [hd,hc]; decide)
  · exact h.nonadjacent_of_opposite c e (by rw [hc,he]; decide)

private theorem universal_certificate_bag_four
    (h : FullHeptagram G b) (hcore : NormalizedHeptagramCore G b)
    (hG : Admissible (VertexExtension G N))
    (m a c d e : V)
    (hm : b m = 4) (hNm : ¬N m)
    (ha : b a = 1) (hNa : N a)
    (hc : b c = 6) (hNc : N c)
    (hd : b d = 3) (hNd : N d)
    (he : b e = 2) (hNe : N e)
    (he_ae : G.Adj a e)
    : False := by
  apply hG.no_co2P3 (some a) (some m) none (some d) (some c) (some e)
  · exact hNa
  · exact hcore.forced_adjacent d e (by rw [hd,he]; decide)
  · exact hcore.forced_adjacent a d (by rw [ha,hd]; decide)
  · exact hcore.forced_adjacent a c (by rw [ha,hc]; decide)
  · exact he_ae
  · exact hcore.forced_adjacent m d (by rw [hm,hd]; decide)
  · exact hcore.forced_adjacent m c (by rw [hm,hc]; decide)
  · exact hcore.forced_adjacent m e (by rw [hm,he]; decide)
  · exact hNd
  · exact hNc
  · exact hNe
  · exact h.nonadjacent_of_opposite a m (by rw [ha,hm]; decide)
  · exact hNm
  · exact h.nonadjacent_of_opposite d c (by rw [hd,hc]; decide)
  · exact h.nonadjacent_of_opposite c e (by rw [hc,he]; decide)

/-- The seven-bag branch, in the normalized labeling. -/
theorem all_bags_occupied_universal_normalized
    (h : FullHeptagram G b) (hcore : NormalizedHeptagramCore G b)
    (hG : Admissible (VertexExtension G N))
    (hall : ∀ i, OccupiedBag b N i) : ∀ v, N v := by
  classical
  choose n hb hN using hall
  have missing_pair (a c : V) (ha : b a = 0) (hc : b c = 2)
      (hNa : ¬N a) (hNc : ¬N c) : ¬G.Adj a c := by
    intro hac
    exact VertexExtension.no_neighbor_path3 hG.2 (n 6) a c (n 3)
      (hN 6) (hN 3) hNa hNc
      (hcore.forced_adjacent _ _ (by rw [hb,ha]; decide)) hac
      (hcore.forced_adjacent _ _ (by rw [hc,hb]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [hb,hc]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [hb,hb]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [ha,hb]; decide))
  have center_misses (m a : V) (hm : b m = 1) (hNm : ¬N m)
      (ha : b a = 0 ∨ b a = 2) (hNa : N a) : ¬G.Adj m a := by
    intro hma
    rcases ha with ha | ha
    · exact universal_certificate_center_left h hcore hG m a (n 3) (n 5) (n 6)
        hm hNm ha hNa (hb 3) (hN 3) (hb 5) (hN 5) (hb 6) (hN 6) hma
    · exact universal_certificate_center_right h hcore hG m a (n 6) (n 4) (n 3)
        hm hNm ha hNa (hb 6) (hN 6) (hb 4) (hN 4) (hb 3) (hN 3) hma
  have center_full (m : V) (hm : b m = 1) : N m := by
    by_contra! hNm
    obtain ⟨a, ha, ham⟩ := (h.linked_consecutive 0).2 m hm
    obtain ⟨c, hc, hmc⟩ := (h.linked_consecutive 1).1 m hm
    have hNa : ¬N a := fun hh => center_misses m a hm hNm (Or.inl ha) hh ham.symm
    have hNc : ¬N c := fun hh => center_misses m c hm hNm (Or.inr hc) hh hmc
    exact missing_pair a c ha hc hNa hNc (h.close_triangle 0 a m c ha hm hc ham hmc)
  have left_full (m : V) (hm : b m = 0) : N m := by
    by_contra! hNm
    obtain ⟨z, hz, hmz⟩ := (h.linked_distance_two 0).1 m hm
    have hNz : N z := by
      by_contra hNz
      exact missing_pair m z hm hz hNm hNz hmz
    have hac (a c : V) (ha : b a = 4) (hNa : N a) (hc : b c = 5) (hNc : N c) :
        ¬G.Adj a c := by
      intro he
      exact universal_certificate_left_pair h hcore hG m z a c (n 6)
        hm hNm hz hNz ha hNa hc hNc (hb 6) (hN 6) hmz he
    obtain ⟨w, hw, hnw⟩ := (h.linked_consecutive 4).1 (n 4) (hb 4)
    have hNw : ¬N w := fun hh => hac (n 4) w (hb 4) (hN 4) hw hh hnw
    exact VertexExtension.no_neighbor_path3 hG.2 (n 4) w m (n 5)
      (hN 4) (hN 5) hNw hNm hnw
      (hcore.forced_adjacent _ _ (by rw [hw,hm]; decide))
      (hcore.forced_adjacent _ _ (by rw [hm,hb]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [hb,hm]; decide))
      (hac (n 4) (n 5) (hb 4) (hN 4) (hb 5) (hN 5))
      (h.same_bag_nonadjacent _ _ (by rw [hw,hb] <;> decide))
  have right_full (m : V) (hm : b m = 2) : N m := by
    classical
    by_contra! hNm
    obtain ⟨z, hz, hzm⟩ := (h.linked_distance_two 0).2 m hm
    have hNz := left_full z hz
    have hac (a c : V) (ha : b a = 5) (hNa : N a) (hc : b c = 4) (hNc : N c) :
        ¬G.Adj a c := by
      intro he
      exact universal_certificate_right_pair h hcore hG m z a c (n 3)
        hm hNm hz hNz ha hNa hc hNc (hb 3) (hN 3) hzm.symm he
    obtain ⟨w, hw, hwn⟩ := (h.linked_consecutive 4).2 (n 5) (hb 5)
    have hNw : ¬N w := fun hh => hac (n 5) w (hb 5) (hN 5) hw hh hwn.symm
    exact VertexExtension.no_neighbor_path3 hG.2 (n 5) w m (n 4)
      (hN 5) (hN 4) hNw hNm hwn.symm
      (hcore.forced_adjacent _ _ (by rw [hw,hm]; decide))
      (hcore.forced_adjacent _ _ (by rw [hm,hb]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [hb,hm]; decide))
      (hac (n 5) (n 4) (hb 5) (hN 5) (hb 4) (hN 4))
      (h.same_bag_nonadjacent _ _ (by rw [hw,hb] <;> decide))
  obtain ⟨a, ha, ha1⟩ := (h.linked_consecutive 0).2 (n 1) (hb 1)
  obtain ⟨c, hc, h1c⟩ := (h.linked_consecutive 1).1 (n 1) (hb 1)
  have hac := h.close_triangle 0 a (n 1) c ha (hb 1) hc ha1 h1c
  have hNa := left_full a ha
  have hNc := right_full c hc
  intro m
  generalize hm : b m = i
  fin_cases i
  · exact left_full m hm
  · exact center_full m hm
  · exact right_full m hm
  · apply Classical.byContradiction
    intro hNm
    exact universal_certificate_bag_three h hcore hG m (n 1) c (n 5) a
      hm hNm (hb 1) (hN 1) hc hNc (hb 5) (hN 5) ha hNa h1c ha1.symm hac.symm
  · apply Classical.byContradiction
    intro hNm
    exact universal_certificate_bag_four h hcore hG m (n 1) (n 6) (n 3) c
      hm hNm (hb 1) (hN 1) (hb 6) (hN 6) (hb 3) (hN 3) hc hNc h1c
  · apply Classical.byContradiction
    intro hNm
    exact universal_certificate_bag_five h hcore hG m (n 1) (n 3) (n 6) a
      hm hNm (hb 1) (hN 1) (hb 3) (hN 3) (hb 6) (hN 6) ha hNa ha1.symm
  · apply Classical.byContradiction
    intro hNm
    exact universal_certificate_bag_six h hcore hG m (n 1) a (n 4) c
      hm hNm (hb 1) (hN 1) ha hNa (hb 4) (hN 4) hc hNc ha1.symm h1c hac

/-- The full seven-bag branch of Appendix A.1.  Normalization is proved from
(S1)--(S6) before the normalized proof is applied. -/
theorem all_bags_occupied_universal
    (h : FullHeptagram G b) (hG : Admissible (VertexExtension G N))
    (hall : ∀ i, OccupiedBag b N i) : ∀ v, N v := by
  obtain ⟨r, hr⟩ := h.exists_normalized_rotation
  have hall' : ∀ i, OccupiedBag (fun v => b v - r) N i := by
    intro i
    obtain ⟨v, hv, hNv⟩ := hall (i + r)
    exact ⟨v, by simp [hv], hNv⟩
  exact (h.rotate r).all_bags_occupied_universal_normalized hr hG hall'

end FullHeptagram
end TwoP3
