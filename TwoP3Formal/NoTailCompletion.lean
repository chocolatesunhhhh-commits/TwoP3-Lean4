import TwoP3Formal.NoTailGeometry
import TwoP3Formal.NoTailPathParity

/-! Completing the neighborhood conditions of a tail from odd-hole exclusion. -/
namespace TwoP3
open SimpleGraph FullHeptagram
namespace HeptagramBagSystem
variable {V : Type*} {G : SimpleGraph V} {H : HeptagramBagSystem G}

/-- The path and neighbor-location clauses (1)--(4) of the tail definition. -/
structure TailSkeleton (H : HeptagramBagSystem G) (t : Fin 7)
    {u v : V} (p : G.Walk u v) : Prop where
  induced : InducedWalk p
  even_length : Even p.length
  outside : ∀ k, k ≤ p.length → p.getVert k ∉ H.carrier
  first_minus : H.MeetsBag u (t - 3)
  first_plus : H.MeetsBag u (t + 3)
  later_miss_opposite : ∀ k, 0 < k → k ≤ p.length → ∀ w : H.carrier,
    (H.bag w = t - 3 ∨ H.bag w = t + 3) → ¬G.Adj (p.getVert k) w
  miss_near : ∀ k, k ≤ p.length → ∀ w : H.carrier,
    (H.bag w = t - 1 ∨ H.bag w = t + 1) → ¬G.Adj (p.getVert k) w
  miss_one_two : ∃ r : Fin 7, (r = t - 2 ∨ r = t + 2) ∧
    ∀ k, k ≤ p.length → ∀ w : H.carrier, H.bag w = r → ¬G.Adj (p.getVert k) w
  last_central : H.MeetsBag v t
  earlier_miss_central : ∀ k, k < p.length → ∀ w : H.carrier,
    H.bag w = t → ¬G.Adj (p.getVert k) w

private theorem opposite_index (t i : Fin 7) (hi : i = t - 3 ∨ i = t + 3) :
    HeptaOpposite i t := by
  revert t i
  decide

private theorem cross_closure_index : ∀ t i j : Fin 7,
    (i = t - 3 ∨ i = t + 3) → (j = t - 3 ∨ j = t + 3) → i ≠ j →
    ∃ k, (k = t - 1 ∨ k = t + 1) ∧ HeptaOpposite i k ∧ HeptaNear j k ∧ HeptaNear t k := by
  decide +kernel

private theorem core_ne_of_bag_ne {a b : H.carrier} (hab : H.bag a ≠ H.bag b) : a.val ≠ b.val :=
  fun h => hab (congrArg H.bag (Subtype.ext h))

namespace TailSkeleton
variable {t : Fin 7} {u v : V} {p : G.Walk u v}

theorem first_outside (h : H.TailSkeleton t p) : u ∉ H.carrier := by
  simpa using h.outside 0 (Nat.zero_le _)

theorem core_not_support (h : H.TailSkeleton t p) (w : H.carrier) : w.val ∉ p.support := by
  intro hw
  obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
  exact h.outside k hkl (hk ▸ w.property)

theorem endAttachments (h : H.TailSkeleton t p) (a b : H.carrier)
    (ha : H.bag a = t - 3 ∨ H.bag a = t + 3) (hua : G.Adj u a)
    (hb : H.bag b = t) (hvb : G.Adj v b) : EndAttachments p a.val b.val := by
  refine ⟨h.core_not_support a, h.core_not_support b, hua.symm, hvb.symm, ?_, ?_⟩
  · intro z hz hzu haz
    obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    have hk0 : 0 < k := by
      by_contra hk0
      have heq : k = 0 := by omega
      subst k
      exact hzu (by simpa only [SimpleGraph.Walk.getVert_zero] using hk.symm)
    have hm := h.later_miss_opposite k hk0 hkl a ha
    rw [hk] at hm
    exact hm haz.symm
  · intro z hz hzv hbz
    obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    have hklt : k < p.length := by
      by_contra hklt
      have heq : k = p.length := by omega
      subst k
      exact hzv (by simpa only [SimpleGraph.Walk.getVert_length] using hk.symm)
    have hm := h.earlier_miss_central k hklt b hb
    rw [hk] at hm
    exact hm hbz.symm

theorem near_misses_support (h : H.TailSkeleton t p) (w : H.carrier)
    (hw : H.bag w = t - 1 ∨ H.bag w = t + 1) :
    ∀ z ∈ p.support, ¬G.Adj w z := by
  intro z hz hwz
  obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  have hn := h.miss_near k hkl w hw
  rw [hk] at hn
  exact hn hwz.symm

theorem opposite_misses_support (h : H.TailSkeleton t p) (w : H.carrier)
    (hw : H.bag w = t - 3 ∨ H.bag w = t + 3) (hum : ¬G.Adj u w) :
    ∀ z ∈ p.support, ¬G.Adj w z := by
  intro z hz hwz
  obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  by_cases hk0 : k = 0
  · subst k
    simp only [SimpleGraph.Walk.getVert_zero] at hk
    exact hum (hk.symm ▸ hwz.symm)
  · have hn := h.later_miss_opposite k (by omega) hkl w hw
    rw [hk] at hn
    exact hn hwz.symm

private theorem first_consecutive_indices : ∀ t r : Fin 7,
    (r = t - 2 ∨ r = t + 2) → ∃ s, ∀ i : Fin 7,
      i ≠ t → i ≠ t - 1 → i ≠ t + 1 → i ≠ r → ThreeConsecutive s i := by
  decide +kernel

theorem first_consecutive (h : H.TailSkeleton t p) (hpos : 0 < p.length) :
    ∃ s, ∀ w : H.carrier, G.Adj u w → ThreeConsecutive s (H.bag w) := by
  obtain ⟨r, hr, hmiss⟩ := h.miss_one_two
  obtain ⟨s, hs⟩ := first_consecutive_indices t r hr
  refine ⟨s, ?_⟩
  intro w huw
  apply hs (H.bag w)
  · intro hw
    exact h.earlier_miss_central 0 hpos w hw (by simpa using huw)
  · intro hw
    exact h.miss_near 0 (Nat.zero_le _) w (Or.inl hw) (by simpa using huw)
  · intro hw
    exact h.miss_near 0 (Nat.zero_le _) w (Or.inr hw) (by simpa using huw)
  · intro hw
    exact hmiss 0 (Nat.zero_le _) w hw (by simpa using huw)

theorem opposite_complete (h : H.TailSkeleton t p) (hG : OddHoleFree G)
    (hpos : 0 < p.length) (a b : H.carrier)
    (ha : H.bag a = t - 3) (hua : G.Adj u a)
    (hb : H.bag b = t + 3) (hub : G.Adj u b) : G.Adj a b := by
  obtain ⟨s, hs⟩ := h.first_consecutive hpos
  apply H.axioms.consecutive_neighbor_parts_complete
    (hG.of_embedding (H.vertexExtensionEmbedding u h.first_outside)) s hs a b hua hub
  rw [ha, hb]
  have hh : ∀ r : Fin 7, r - 3 ≠ r + 3 := by decide
  exact hh t

/-- The two first-vertex neighbor sets also miss opposite nonneighbors. -/
theorem opposite_cross_nonadjacent (h : H.TailSkeleton t p) (hG : OddHoleFree G)
    (a m : H.carrier)
    (ha : H.bag a = t - 3 ∨ H.bag a = t + 3) (hua : G.Adj u a)
    (hm : H.bag m = t - 3 ∨ H.bag m = t + 3) (hum : ¬G.Adj u m)
    (ham : H.bag a ≠ H.bag m) : ¬G.Adj a m := by
  intro hamG
  obtain ⟨b, hb, hvb⟩ := h.last_central
  obtain ⟨k, hk, hak, hmk, htk⟩ := cross_closure_index t (H.bag a) (H.bag m) ha hm ham
  have hmb : HeptaOpposite (H.bag m) (H.bag b) := hb ▸ opposite_index t (H.bag m) hm
  obtain ⟨w, hw, hmw, hbw⟩ := H.axioms.common_neighbor_of_opposite m b k hmb hmk (hb ▸ htk)
  have habO : HeptaOpposite (H.bag a) (H.bag b) := hb ▸ opposite_index t (H.bag a) ha
  have habne := core_ne_of_bag_ne habO.ne
  have habN : ¬G.Adj a b := H.axioms.nonadjacent_of_opposite a b habO
  have hmB : m.val ≠ b.val := core_ne_of_bag_ne hmb.ne
  have hwA : w.val ≠ a.val := core_ne_of_bag_ne (by simpa only [hw] using hak.ne.symm)
  have hwB : w.val ≠ b.val := core_ne_of_bag_ne (by simpa only [hw, hb] using htk.ne.symm)
  have haW : ¬G.Adj a w := H.axioms.nonadjacent_of_opposite a w (by simpa only [hw] using hak)
  have hmN : ¬G.Adj m b := H.axioms.nonadjacent_of_opposite m b hmb
  have tips := h.endAttachments a b ha hua hb hvb
  have hodd := tips.odd_of_three_edge_closure h.induced hG habne habN m w
    (h.core_not_support m) (h.core_not_support w) hamG.ne.symm hmB hwA hwB
    hamG hmw hbw.symm haW hmN (h.opposite_misses_support m hm hum)
    (h.near_misses_support w (by simpa only [hw] using hk))
  exact (Nat.not_even_iff_odd.mpr hodd) h.even_length

private theorem central_closure_index : ∀ t j : Fin 7,
    (j = t - 1 ∨ j = t + 1) → ∃ s k,
      (s = t - 3 ∨ s = t + 3) ∧ (k = t - 1 ∨ k = t + 1) ∧
      ((j = t - 1 ∧ k = t + 1) ∨ (k = t - 1 ∧ j = t + 1)) ∧
      HeptaNear j k ∧ HeptaOpposite s k ∧
      (∀ e, ForcedComplete e t j ∨ ForcedComplete e s j) := by
  decide +kernel

/-- A last-vertex neighbor in the central bag is complete to both near bags. -/
theorem central_adj_near (h : H.TailSkeleton t p) (hG : OddHoleFree G)
    (b wj : H.carrier) (hb : H.bag b = t) (hvb : G.Adj v b)
    (hj : H.bag wj = t - 1 ∨ H.bag wj = t + 1) : G.Adj b wj := by
  by_contra hnonadj
  obtain ⟨s, k, hs, hk, hcase, hjk, hsk, hforced⟩ := central_closure_index t (H.bag wj) hj
  have hmeet : H.MeetsBag u s := by
    rcases hs with hs | hs
    · simpa only [hs] using h.first_minus
    · simpa only [hs] using h.first_plus
  obtain ⟨a, ha, hua⟩ := hmeet
  obtain ⟨wk, hwk, hjwk⟩ := (H.axioms.linked_of_near (H.bag wj) k hjk).1 wj rfl
  have hbW : G.Adj b wk := by
    by_contra hbW
    rcases hcase with ⟨hjm, hkp⟩ | ⟨hkm, hjp⟩
    · exact H.axioms.miss_triangle (t - 1) wj b wk hjm
        (by rw [hb]; ring) (by rw [hwk, hkp]; ring)
        (fun hh => hnonadj hh.symm) hbW hjwk
    · exact H.axioms.miss_triangle (t - 1) wk b wj (hwk.trans hkm)
        (by rw [hb]; ring) (by rw [hjp]; ring)
        (fun hh => hbW hh.symm) hnonadj hjwk.symm
  have hnot : ¬BagsComplete (G.induce H.carrier) H.bag t (H.bag wj) := by
    intro hc
    exact hnonadj (hc b wj hb rfl)
  have hcomplete := H.axioms.complete_transfer t (H.bag wj) s (H.bag wj) hnot hforced
  have haJ : G.Adj a wj := hcomplete a wj ha rfl
  have haopp : H.bag a = t - 3 ∨ H.bag a = t + 3 := by simpa only [ha] using hs
  have habO : HeptaOpposite (H.bag a) (H.bag b) := by
    simpa only [hb] using opposite_index t (H.bag a) haopp
  have habne := core_ne_of_bag_ne habO.ne
  have habN : ¬G.Adj a b := H.axioms.nonadjacent_of_opposite a b habO
  have hjB : wj.val ≠ b.val := core_ne_of_bag_ne (by
    rw [hb]
    rcases hj with hj | hj <;> rw [hj] <;> fin_cases t <;> decide)
  have hkA : wk.val ≠ a.val := core_ne_of_bag_ne (by simpa only [ha, hwk] using hsk.ne.symm)
  have haK : ¬G.Adj a wk := H.axioms.nonadjacent_of_opposite a wk (by
    simpa only [ha, hwk] using hsk)
  have tips := h.endAttachments a b haopp hua hb hvb
  have hodd := tips.odd_of_three_edge_closure h.induced hG habne habN wj wk
    (h.core_not_support wj) (h.core_not_support wk) haJ.ne.symm hjB hkA hbW.ne.symm
    haJ hjwk hbW.symm haK (fun hh => hnonadj hh.symm)
    (h.near_misses_support wj hj) (h.near_misses_support wk (by simpa only [hwk] using hk))
  exact (Nat.not_even_iff_odd.mpr hodd) h.even_length

/-- The central neighbor set is complete to the four required near bags. -/
theorem central_complete (h : H.TailSkeleton t p) (hG : OddHoleFree G)
    (b w : H.carrier) (hb : H.bag b = t) (hvb : G.Adj v b)
    (hw : H.bag w = t - 2 ∨ H.bag w = t - 1 ∨
      H.bag w = t + 1 ∨ H.bag w = t + 2) : G.Adj b w := by
  rcases hw with hw | hw | hw | hw
  · obtain ⟨m, hm, hwm⟩ := (H.axioms.linked_consecutive (t - 2)).1 w hw
    have hm' : H.bag m = t - 1 := by convert hm using 1 <;> ring
    have hbm := h.central_adj_near hG b m hb hvb (Or.inl hm')
    exact (H.axioms.close_triangle (t - 2) w m b hw hm
      (by rw [hb]; ring) hwm hbm.symm).symm
  · exact h.central_adj_near hG b w hb hvb (Or.inl hw)
  · exact h.central_adj_near hG b w hb hvb (Or.inr hw)
  · obtain ⟨m, hm, hmw⟩ := (H.axioms.linked_consecutive (t + 1)).2 w
      (by rw [hw]; ring)
    exact H.axioms.close_triangle t b m w hb hm hw
      (h.central_adj_near hG b m hb hvb (Or.inr hm)) hmw

/-- In an odd-hole-free graph, positive-length tail location clauses imply
all remaining cross-neighborhood and central-completeness clauses. -/
theorem toTail (h : H.TailSkeleton t p) (hG : OddHoleFree G)
    (hpos : 0 < p.length) : H.IsTail t p := by
  refine {
    induced := h.induced
    even_length := h.even_length
    outside := h.outside
    first_minus := h.first_minus
    first_plus := h.first_plus
    later_miss_opposite := h.later_miss_opposite
    miss_near := h.miss_near
    miss_one_two := h.miss_one_two
    last_central := h.last_central
    earlier_miss_central := h.earlier_miss_central
    opposite_complete := h.opposite_complete hG hpos
    minus_misses_plus := ?_
    plus_misses_minus := ?_
    central_complete := h.central_complete hG }
  · intro a b ha hua hb hub
    apply h.opposite_cross_nonadjacent hG a b (Or.inl ha) hua (Or.inr hb) hub
    rw [ha, hb]
    fin_cases t <;> decide
  · intro a b ha hua hb hub
    apply h.opposite_cross_nonadjacent hG a b (Or.inr ha) hua (Or.inl hb) hub
    rw [ha, hb]
    fin_cases t <;> decide

end TailSkeleton
end HeptagramBagSystem
end TwoP3
