import TwoP3Formal.PathObstructionTypeFive

/-! Appendix A.3: exclusion of final tail type 6 (index 5). -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

private theorem region_end_or_interior {u v : V} (p : G.Walk u v) {z : V}
    (hz : z ∈ tailRegion p) : z = v ∨ z ∈ pathInterior p := by
  obtain ⟨k, hk0, hkl, hkz⟩ := hz
  by_cases hk : k = p.length
  · left
    subst k
    simpa only [SimpleGraph.Walk.getVert_length] using hkz.symm
  · exact Or.inr ⟨k, hk0, by omega, hkz⟩

namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

private theorem positive_of_two_step {t : Fin 7} {u v : V} {p : G.Walk u v}
    (hp : H.IsTail t p) (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G))
    (hmax : H.IsMaximal) (w : H.carrier)
    (hw : H.bag w = t - 2 ∨ H.bag w = t + 2) (huw : G.Adj u w) : 0 < p.length := by
  by_contra hn
  have hy := hp.isY_of_zero hG hT hmax (by omega)
  have hs := (hy.support (H.bag w)).mp ⟨w, rfl, huw⟩
  exact (show ∀ t i : Fin 7, (i=t-2 ∨ i=t+2) → ¬YSupport t i from by decide) t _ hw hs

namespace PathObstructionData

/-- Claim A.8 (`clm:not-type-six`): the final contained tail cannot have
zero-based type 5. The path length is unrestricted. -/
theorem not_last_type_five {u v : V} {p : G.Walk u v}
    (hp : H.PathObstructionData 0 p) (hr : H.PathObstructionData 5 p.reverse)
    (hmin : hp.IsMinimal) (hG : Admissible G) (hNoT : ¬Nonempty (T11 ↪g G))
    (hmax : H.IsMaximal) (hv1 : H.MeetsBag v 1)
    {a b : V} (S : G.Walk u a) (T : G.Walk v b)
    (hS : H.IsTail 0 S) (hT : H.IsTail 5 T)
    (hSsub : ∀ z ∈ S.support, z ∈ p.support)
    (hTsub : ∀ z ∈ T.support, z ∈ p.support) : False := by
  classical
  have hminR : hr.IsMinimal := hmin.reverse hr
  obtain ⟨w1, hw1, hvw1⟩ := hv1
  obtain ⟨w4, hw4, huw4⟩ := hS.first_minus
  change H.bag w4 = 4 at hw4
  have only4 (z : V) (hz : z ∈ p.support) (hzu : z ≠ u) : ¬G.Adj w4.val z := by
    intro he
    have hzR : z ∈ p.reverse.support := by simpa using hz
    exact hzu (hr.near_only_last hminR z hzR w4 (Or.inl hw4) he.symm)
  have tips41 : EndAttachments p w4.val w1.val :=
    ⟨hp.core_not_support w4, hp.core_not_support w1, huw4.symm, hvw1.symm,
      only4, hp.right_miss_of_near hmin w1 (Or.inr hw1)⟩
  have hn41 : ¬G.Adj w4 w1 := H.axioms.nonadjacent_of_opposite w4 w1
    (by rw [hw4, hw1]; decide)
  have hne41 : w4.val ≠ w1.val := by
    intro he
    have hh := congrArg H.bag (Subtype.ext he)
    rw [hw4, hw1] at hh
    exact (by decide : (4 : Fin 7) ≠ 1) hh
  obtain ⟨w6, hw6, hw4w6, hw1w6⟩ := H.axioms.common_neighbor 6 6 (by decide) w4 w1 hw4 hw1
  have hm6 : ∀ z ∈ p.support, ¬G.Adj w6.val z := by
    intro z hz he
    have hzv := hp.near_only_last hmin z hz w6 (Or.inl hw6) he.symm
    exact hr.first_misses_near w6 (Or.inr hw6) (hzv ▸ he.symm)
  have heven : Even p.length := tips41.even_of_common_neighbor hp.induced hG.2 hne41 hn41
    w6 (hp.core_not_support w6) hw4w6.symm hw1w6.symm hm6
  have hevenR : Even p.reverse.length := by simpa using heven
  have hn : 2 ≤ p.length := by obtain ⟨k, hk⟩ := heven; have hh := hp.positive; omega
  obtain ⟨r, hconf⟩ := hp.interior_confinement hG hNoT hmax hn
  have hSinside (k : ℕ) (hk0 : 0 < k) (hkl : k ≤ S.length) : S.getVert k ∈ pathInterior p :=
    hp.later_contained_tail_internal hS hSsub (Or.inr ⟨w1, hw1, hvw1⟩) k hk0 hkl
  have hTinside (k : ℕ) (hk0 : 0 < k) (hkl : k ≤ T.length) : T.getVert k ∈ pathInterior p := by
    rw [← pathInterior_reverse p]
    exact hr.later_contained_tail_internal hT
      (fun z hz => by simpa using hTsub z hz) (Or.inl ⟨w4, hw4, huw4⟩) k hk0 hkl
  obtain ⟨w3, hw3, huw3, hw1w3⟩ := hS.forward_neighbor w1 hw1
  change H.bag w3 = 3 at hw3
  obtain ⟨w2, hw2, hvw2, hw4w2⟩ := hT.backward_neighbor w4 hw4
  change H.bag w2 = 2 at hw2
  have seen3 : ∃ z ∈ tailRegion p, G.Adj z w3 := by
    by_contra hm
    have hmiss : ∀ z ∈ tailRegion p, ¬G.Adj z w3 := fun z hz he => hm ⟨z, hz, he⟩
    exact (hp.endAttachments hmin w3 w1 huw3 hvw1 hmiss (Or.inr hw1)).nonadjacent_of_even
      hp.induced hG.2 heven hp.positive hw1w3.symm
  have seen2 : ∃ z ∈ tailRegion p.reverse, G.Adj z w2 := by
    by_contra hm
    have hmiss : ∀ z ∈ tailRegion p.reverse, ¬G.Adj z w2 := fun z hz he => hm ⟨z, hz, he⟩
    exact (hr.endAttachments hminR w2 w4 hvw2 huw4 hmiss (Or.inl hw4)).nonadjacent_of_even
      hr.induced hG.2 hevenR hr.positive hw4w2.symm
  have side2_propagates (hu2 : G.Adj u w2) : ThreeConsecutive r 2 := by
    have hSpos := positive_of_two_step hS hG hNoT hmax w2 (Or.inr hw2) hu2
    obtain ⟨k, hk0, hkl, w, hw, hkw⟩ := hS.extra_neighbor_propagates hG.2 hSpos 2
      (Or.inr rfl) ⟨w2, hw2, hu2⟩
    exact hw ▸ hconf w ⟨S.getVert k, hSinside k hk0 hkl, hkw⟩
  have hv3 : ¬G.Adj v w3 := by
    intro hv3
    have hTpos := positive_of_two_step hT hG hNoT hmax w3 (Or.inl hw3) hv3
    obtain ⟨k, hk0, hkl, w, hw, hkw⟩ := hT.extra_neighbor_propagates hG.2 hTpos 3
      (Or.inl rfl) ⟨w3, hw3, hv3⟩
    have hr3 : ThreeConsecutive r 3 := hw ▸ hconf w ⟨T.getVert k, hTinside k hk0 hkl, hkw⟩
    obtain ⟨c, hc, hbc⟩ := hT.last_central
    have hbI : b ∈ pathInterior p := by simpa using hTinside T.length hTpos le_rfl
    have hr5 : ThreeConsecutive r 5 := hc ▸ hconf c ⟨b, hbI, hbc⟩
    have hnot2 : ¬ThreeConsecutive r 2 :=
      (show ∀ r : Fin 7, ThreeConsecutive r 3 → ThreeConsecutive r 5 →
        ¬ThreeConsecutive r 2 from by decide) r hr3 hr5
    obtain ⟨z, hz, hzw2⟩ := seen2
    rcases region_end_or_interior p.reverse hz with hzu | hzI
    · exact hnot2 (side2_propagates (hzu ▸ hzw2))
    · rw [pathInterior_reverse] at hzI
      exact hnot2 (hw2 ▸ hconf w2 ⟨z, hzI, hzw2⟩)
  have hr3 : ThreeConsecutive r 3 := by
    obtain ⟨z, hz, hzw3⟩ := seen3
    rcases region_end_or_interior p hz with hzv | hzI
    · exact (hv3 (hzv ▸ hzw3)).elim
    · exact hw3 ▸ hconf w3 ⟨z, hzI, hzw3⟩
  have hu2 : ¬G.Adj u w2 := by
    intro hu2
    have hSpos := positive_of_two_step hS hG hNoT hmax w2 (Or.inr hw2) hu2
    obtain ⟨c, hc, hac⟩ := hS.last_central
    have haI : a ∈ pathInterior p := by simpa using hSinside S.length hSpos le_rfl
    have hr0 : ThreeConsecutive r 0 := hc ▸ hconf c ⟨a, haI, hac⟩
    exact (show ∀ r : Fin 7, ThreeConsecutive r 0 → ¬ThreeConsecutive r 3 from by decide) r hr0 hr3
  have hr2 : ThreeConsecutive r 2 := by
    obtain ⟨z, hz, hzw2⟩ := seen2
    rcases region_end_or_interior p.reverse hz with hzu | hzI
    · exact (hu2 (hzu ▸ hzw2)).elim
    · rw [pathInterior_reverse] at hzI
      exact hw2 ▸ hconf w2 ⟨z, hzI, hzw2⟩
  have hnot0 : ¬ThreeConsecutive r 0 :=
    (show ∀ r : Fin 7, ThreeConsecutive r 2 → ThreeConsecutive r 3 →
      ¬ThreeConsecutive r 0 from by decide) r hr2 hr3
  have hm0 (w : H.carrier) (hw : H.bag w = 0) : ∀ z ∈ tailRegion p, ¬G.Adj z w := by
    intro z hz hzw
    rcases region_end_or_interior p hz with hzv | hzI
    · have hvw : G.Adj v w := hzv ▸ hzw
      have hTpos := positive_of_two_step hT hG hNoT hmax w (Or.inr hw) hvw
      obtain ⟨k, hk0, hkl, c, hc, hkc⟩ := hT.extra_neighbor_propagates hG.2 hTpos 0
        (Or.inr rfl) ⟨w, hw, hvw⟩
      exact hnot0 (hc ▸ hconf c ⟨T.getVert k, hTinside k hk0 hkl, hkc⟩)
    · exact hnot0 (hw ▸ hconf w ⟨z, hzI, hzw⟩)
  have hSzero : S.length = 0 := by
    by_contra hSzero
    have hSpos : 0 < S.length := by omega
    obtain ⟨c, hc, hac⟩ := hS.last_central
    have haI : a ∈ pathInterior p := by simpa using hSinside S.length hSpos le_rfl
    exact hnot0 (hc ▸ hconf c ⟨a, haI, hac⟩)
  have hyu := hS.isY_of_zero hG hNoT hmax hSzero
  obtain ⟨w0, hw0, huw0⟩ := (hyu.support 0).mpr (by decide)
  have hw0w1 := hyu.central_complete w0 w1 hw0 huw0 (Or.inr (Or.inr (Or.inl hw1)))
  exact (hp.endAttachments hmin w0 w1 huw0 hvw1 (hm0 w0 hw0) (Or.inr hw1)).nonadjacent_of_even
    hp.induced hG.2 heven hp.positive hw0w1

end PathObstructionData
end HeptagramBagSystem
end TwoP3
