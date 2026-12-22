import TwoP3Formal.PathObstruction
import TwoP3Formal.PathObstructionWalks
import TwoP3Formal.NoTail

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem InducedWalk.mem_tailRegion_iff {u v : V} {p : G.Walk u v}
    (hp : InducedWalk p) (x : V) :
    x∈tailRegion p ↔ x∈p.support ∧ x≠u := by
  constructor
  · rintro ⟨k,hk0,hkl,hkx⟩
    refine ⟨hkx ▸ p.getVert_mem_support k,?_⟩
    intro he
    have hh := hp.1.getVert_injOn hkl (show 0≤p.length by omega)
      (by simpa only [SimpleGraph.Walk.getVert_zero] using hkx.trans he)
    omega
  · rintro ⟨hx,hxu⟩
    obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    refine ⟨k,?_,hkl,hkx⟩
    by_contra hn
    have hk0 : k=0 := by omega
    subst k
    exact hxu (by simpa using hkx.symm)

namespace HeptagramBagSystem
namespace PathObstructionData
variable {H : HeptagramBagSystem G} {t : Fin 7} {u v : V} {p : G.Walk u v}

theorem endpoint_or_internal (hp : H.PathObstructionData t p) (x : V) (hx : x∈p.support) :
    x=u ∨ x=v ∨ H.ObstructionInternal x := by
  obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  by_cases hk0 : k=0
  · subst k
    exact Or.inl (by simpa using hkx.symm)
  by_cases hklen : k=p.length
  · subst k
    exact Or.inr (Or.inl (by simpa using hkx.symm))
  exact Or.inr (Or.inr (hkx ▸ hp.internal k (by omega) (by omega)))

theorem support_outside (hp : H.PathObstructionData t p) :
    ∀z∈p.support,z∉H.carrier ∧ ¬H.IsCompleteVertex z := by
  intro z hz
  obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  exact hkx ▸ ⟨hp.outside k hkl,hp.noncomplete k hkl⟩

theorem left_miss_of_region (hp : H.PathObstructionData t p) (a : H.carrier)
    (hm : ∀z∈tailRegion p,¬G.Adj z a) :
    ∀z∈p.support,z≠u → ¬G.Adj a z := by
  intro z hz hzu haz
  exact hm z ((hp.induced.mem_tailRegion_iff z).mpr ⟨hz,hzu⟩) haz.symm

theorem right_miss_of_near (hp : H.PathObstructionData t p) (hmin : hp.IsMinimal)
    (b : H.carrier) (hb : H.bag b=t-1 ∨ H.bag b=t+1) :
    ∀z∈p.support,z≠v → ¬G.Adj b z := by
  intro z hz hzv hbz
  obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  have hklt : k<p.length := by
    by_contra hn
    have he : k=p.length := by omega
    subst k
    exact hzv (by simpa using hkx.symm)
  exact hp.earlier_misses_near hmin k hklt b hb (hkx.symm ▸ hbz.symm)

theorem endAttachments (hp : H.PathObstructionData t p) (hmin : hp.IsMinimal)
    (a b : H.carrier) (hua : G.Adj u a) (hvb : G.Adj v b)
    (hma : ∀z∈tailRegion p,¬G.Adj z a) (hb : H.bag b=t-1 ∨ H.bag b=t+1) :
    EndAttachments p a.val b.val :=
  ⟨hp.core_not_support a,hp.core_not_support b,hua.symm,hvb.symm,
    hp.left_miss_of_region a hma,hp.right_miss_of_near hmin b hb⟩

theorem near_only_last (hp : H.PathObstructionData t p) (hmin : hp.IsMinimal)
    (z : V) (hz : z∈p.support) (w : H.carrier)
    (hw : H.bag w=t-1 ∨ H.bag w=t+1) (hzw : G.Adj z w) : z=v := by
  by_contra hzv
  exact hp.right_miss_of_near hmin w hw z hz hzv hzw.symm

private theorem core_ne {a b : H.carrier} (hh : H.bag a≠H.bag b) : a.val≠b.val :=
  fun he => hh (congrArg H.bag (Subtype.ext he))

theorem miss_support_of_region (hp : H.PathObstructionData t p)
    (a : H.carrier) (hua : ¬G.Adj u a) (hm : ∀z∈tailRegion p,¬G.Adj z a) :
    ∀z∈p.support,¬G.Adj a z := by
  intro z hz he
  by_cases hzu : z=u
  · exact hua (hzu ▸ he.symm)
  · exact hp.left_miss_of_region a hm z hz hzu he

private theorem no_last_tail_setup {u v : V} {p : G.Walk u v}
    (hp : H.PathObstructionData 0 p)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hv1 : H.MeetsBag v 1)
    (hlast : ¬∃s : Fin 7, ∃c : V, ∃q : G.Walk v c,
      H.IsTail s q ∧ ∀z∈q.support,z∈p.support) :
    (∃r : Fin 7, ∀w : H.carrier,
      (∃z∈tailRegion p,G.Adj z w) → ThreeConsecutive r (H.bag w)) ∧
    (∃c : V, ∃S : G.Walk u c,H.IsTail 0 S ∧ ∀z∈S.support,z∈p.support) := by
  classical
  have hYsub : ∀z∈tailRegion p,z∈p.support :=
    fun z hz => ((hp.induced.mem_tailRegion_iff z).mp hz).1
  have houtY : ∀z∈tailRegion p,z∉H.carrier ∧ ¬H.IsCompleteVertex z :=
    fun z hz => hp.support_outside z (hYsub z hz)
  have hntY : ¬H.ContainsTail (tailRegion p) := by
    rintro ⟨a,ha,s,c,q,hq,hqsub⟩
    rcases hp.endpoint_or_internal a (hYsub a ha) with hau | hav | hai
    · exact ((hp.induced.mem_tailRegion_iff a).mp ha).2 hau
    · subst a
      exact hlast ⟨s,c,q,hq,fun z hz => hYsub z (hqsub z hz)⟩
    · exact hai.2.2 s ⟨c,q,hq⟩
  refine ⟨H.no_tail_confinement hG hT hmax (tailRegion p)
    (tailRegion_connected p hp.positive) houtY hntY,?_⟩
  obtain ⟨w1,hw1,hvw1⟩ := hv1
  obtain ⟨c0,Q,hQ⟩ := hp.first_type
  obtain ⟨w4,hw4,huw4⟩ := hQ.first_minus
  have hbad : ¬∃s : Fin 7, ∀w : H.carrier,
      (∃x∈({z | z∈p.support} : Set V),G.Adj x w) → ThreeConsecutive s (H.bag w) := by
    rintro ⟨s,hs⟩
    have hs1 := hs w1 ⟨v,p.end_mem_support,hvw1⟩
    have hs4 := hs w4 ⟨u,p.start_mem_support,huw4⟩
    rw [hw1] at hs1
    rw [hw4] at hs4
    exact (show ∀s : Fin 7, ThreeConsecutive s 1 → ThreeConsecutive s 4 → False from by decide) s hs1 hs4
  obtain ⟨a,ha,s,c,S,hS,hSsub⟩ := H.find_tail_of_not_consecutive hG hT hmax
    {z | z∈p.support} p.connected_induce_support hp.support_outside hbad
  rcases hp.endpoint_or_internal a ha with hau | hav | hai
  · subst a
    have he := H.unique_tail_type hG.2 (H.noVConfinement hG hT hmax) hQ hS
    subst s
    exact ⟨c,S,hS,hSsub⟩
  · subst a
    exact (hlast ⟨s,c,S,hS,hSsub⟩).elim
  · exact (hai.2.2 s ⟨c,S,hS⟩).elim

private theorem even_of_tail_region_confinement {u v : V} {p : G.Walk u v}
    (hp : H.PathObstructionData 0 p) (hmin : hp.IsMinimal)
    (hG : OddHoleFree G) (hv1 : H.MeetsBag v 1)
    (r : Fin 7) (hr : ∀w : H.carrier,
      (∃z∈tailRegion p,G.Adj z w) → ThreeConsecutive r (H.bag w)) : Even p.length := by
  classical
  apply Classical.byContradiction
  intro hodd
  have hYv : v∈tailRegion p := ⟨p.length,hp.positive,le_rfl,by simp⟩
  obtain ⟨w1,hw1,hvw1⟩ := hv1
  obtain ⟨w3,hw3,huw3,hw1w3⟩ := hp.first_type.forward_neighbor w1 hw1
  change H.bag w3=3 at hw3
  obtain ⟨c0,Q,hQ⟩ := hp.first_type
  obtain ⟨w4,hw4,huw4⟩ := hQ.first_minus
  have hr1 : ThreeConsecutive r 1 := hw1 ▸ hr w1 ⟨v,hYv,hvw1⟩
  have hmiss45 (w : H.carrier) (hw : H.bag w=4 ∨ H.bag w=5) :
      ∀z∈tailRegion p,¬G.Adj z w := by
    intro z hz he
    have hi := hr w ⟨z,hz,he⟩
    exact (show ∀r j : Fin 7, ThreeConsecutive r 1 →
      (j=4 ∨ j=5) → ¬ThreeConsecutive r j from by decide) r _ hr1 hw hi
  have tips41 := hp.endAttachments hmin w4 w1 huw4 hvw1 (hmiss45 w4 (Or.inl hw4)) (Or.inr hw1)
  have hn41 : ¬G.Adj w4 w1 := H.axioms.nonadjacent_of_opposite w4 w1
    (by rw [hw4,hw1]; decide)
  have hne41 : w4.val≠w1.val := core_ne (by rw [hw4,hw1]; decide)
  obtain ⟨w6,hw6,hw4w6,hw1w6⟩ := H.axioms.common_neighbor 6 6 (by decide) w4 w1 hw4 hw1
  have hv6 : G.Adj v w6 := by
    apply Classical.byContradiction
    intro hnv6
    apply hodd
    apply tips41.even_of_common_neighbor hp.induced hG hne41 hn41 w6
      (hp.core_not_support w6) hw4w6.symm hw1w6.symm
    intro z hz he
    have hzv := hp.near_only_last hmin z hz w6 (Or.inl hw6) he.symm
    exact hnv6 (hzv ▸ he.symm)
  have hr6 : ThreeConsecutive r 6 := hw6 ▸ hr w6 ⟨v,hYv,hv6⟩
  have hloc (z : V) (hz : z∈tailRegion p) (w : H.carrier) (he : G.Adj z w) :
      H.bag w=6 ∨ H.bag w=0 ∨ H.bag w=1 :=
    (show ∀r j : Fin 7, ThreeConsecutive r 1 → ThreeConsecutive r 6 →
      ThreeConsecutive r j → j=6 ∨ j=0 ∨ j=1 from by decide) r _ hr1 hr6 (hr w ⟨z,hz,he⟩)
  have hm3 : ∀z∈tailRegion p,¬G.Adj z w3 := by
    intro z hz he
    have hh := hloc z hz w3 he
    rw [hw3] at hh
    exact (by decide : ¬((3 : Fin 7)=6 ∨ (3 : Fin 7)=0 ∨ (3 : Fin 7)=1)) hh
  obtain ⟨w5,hw5,hw6w5,hw3w5⟩ := H.axioms.common_neighbor 1 5 (by decide) w6 w3 hw6 hw3
  have hm5 : ∀z∈tailRegion p,¬G.Adj z w5 := hmiss45 w5 (Or.inr hw5)
  have hu5 : G.Adj u w5 := by
    apply Classical.byContradiction
    intro hnu5
    apply hodd
    apply (hp.endAttachments hmin w3 w6 huw3 hv6 hm3 (Or.inl hw6)).even_of_common_neighbor
      hp.induced hG (core_ne (by rw [hw3,hw6]; decide))
      (H.axioms.nonadjacent_of_opposite w3 w6 (by rw [hw3,hw6]; decide))
      w5 (hp.core_not_support w5) hw3w5.symm hw6w5.symm
    exact hp.miss_support_of_region w5 hnu5 hm5
  have hu2 (w : H.carrier) (hw : H.bag w=2) : ¬G.Adj u w := by
    obtain ⟨s,hs,hms⟩ := hQ.miss_one_two
    rcases hs with hs | hs
    · have hh := hms 0 (Nat.zero_le _) w5 (hw5.trans hs.symm)
      exact (hh (by simpa using hu5)).elim
    · simpa only [SimpleGraph.Walk.getVert_zero] using hms 0 (Nat.zero_le _) w (hw.trans hs.symm)
  obtain ⟨w2,hw2,hw4w2,hw1w2⟩ := H.axioms.common_neighbor 6 2 (by decide) w4 w1 hw4 hw1
  have hm2 : ∀z∈tailRegion p,¬G.Adj z w2 := by
    intro z hz he
    have hh := hloc z hz w2 he
    rw [hw2] at hh
    exact (by decide : ¬((2 : Fin 7)=6 ∨ (2 : Fin 7)=0 ∨ (2 : Fin 7)=1)) hh
  exact hodd (tips41.even_of_common_neighbor hp.induced hG hne41 hn41
    w2 (hp.core_not_support w2) hw4w2.symm hw1w2.symm
    (hp.miss_support_of_region w2 (hu2 w2 hw2) hm2))

/-- The central claim of Appendix A.3 supplies an actual contained tail
at the last vertex of a minimal counterexample. -/
theorem last_contained_tail {u v : V} {p : G.Walk u v}
    (hp : H.PathObstructionData 0 p) (hmin : hp.IsMinimal)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hv1 : H.MeetsBag v 1) :
    ∃s : Fin 7, ∃c : V, ∃q : G.Walk v c,
      H.IsTail s q ∧ ∀z∈q.support,z∈p.support := by
  classical
  by_contra hlast
  obtain ⟨⟨r,hr⟩,c,S,hS,hSsub⟩ := hp.no_last_tail_setup hG hT hmax hv1 hlast
  have heven := hp.even_of_tail_region_confinement hmin hG.2 hv1 r hr
  have hYv : v∈tailRegion p := ⟨p.length,hp.positive,le_rfl,by simp⟩
  obtain ⟨w1,hw1,hvw1⟩ := hv1
  obtain ⟨w3,hw3,huw3,hw1w3⟩ := hp.first_type.forward_neighbor w1 hw1
  change H.bag w3=3 at hw3
  have hr1 : ThreeConsecutive r 1 := hw1 ▸ hr w1 ⟨v,hYv,hvw1⟩
  have hY3 : ∃z∈tailRegion p,G.Adj z w3 := by
    apply Classical.byContradiction
    intro hn
    have hm3 : ∀z∈tailRegion p,¬G.Adj z w3 := fun z hz he => hn ⟨z,hz,he⟩
    exact (hp.endAttachments hmin w3 w1 huw3 hvw1 hm3 (Or.inr hw1)).nonadjacent_of_even
      hp.induced hG.2 heven hp.positive hw1w3.symm
  have hr3 : ThreeConsecutive r 3 := hw3 ▸ hr w3 hY3
  have hm0 (w : H.carrier) (hw : H.bag w=0) : ∀z∈tailRegion p,¬G.Adj z w := by
    intro z hz he
    have hh := hr w ⟨z,hz,he⟩
    rw [hw] at hh
    exact (show ∀r : Fin 7, ThreeConsecutive r 1 → ThreeConsecutive r 3 →
      ¬ThreeConsecutive r 0 from by decide) r hr1 hr3 hh
  have hS0 : S.length=0 := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨w,hw,hcw⟩ := hS.last_central
    have hcY : c∈tailRegion p := by
      apply (hp.induced.mem_tailRegion_iff c).mpr
      refine ⟨hSsub c S.end_mem_support,?_⟩
      intro he
      have hh := hS.induced.1.getVert_injOn (show S.length≤S.length from le_rfl)
        (show 0≤S.length by omega) (by simpa using he)
      omega
    exact hm0 w hw c hcY hcw
  have hyu := hS.isY_of_zero hG hT hmax hS0
  obtain ⟨w0,hw0,huw0⟩ := (hyu.support 0).mpr (by decide)
  have hw0w1 := hyu.central_complete w0 w1 hw0 huw0 (Or.inr (Or.inr (Or.inl hw1)))
  exact (hp.endAttachments hmin w0 w1 huw0 hvw1 (hm0 w0 hw0) (Or.inr hw1)).nonadjacent_of_even
    hp.induced hG.2 heven hp.positive hw0w1

/-- The contained last-vertex tail has one of the two remaining types. -/
theorem last_tail_type {u v c : V} {p : G.Walk u v} {q : G.Walk v c} {s : Fin 7}
    (hp : H.PathObstructionData 0 p) (hmin : hp.IsMinimal)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hv1 : H.MeetsBag v 1) (hq : H.IsTail s q)
    (hsub : ∀z∈q.support,z∈p.support) : s=4 ∨ s=5 := by
  classical
  obtain ⟨w1,hw1,hvw1⟩ := hv1
  fin_cases s
  · have hh := hq.miss_near 0 (Nat.zero_le _) w1 (Or.inr hw1)
    exact (hh (by simpa using hvw1)).elim
  · have hy := (show H.IsVVertex 1 v from ⟨c,q,hq⟩).isY_of_central_neighbor
      hG hT hmax ⟨w1,hw1,hvw1⟩
    exact (hp.last_notYplus hy).elim
  · have hh := hq.miss_near 0 (Nat.zero_le _) w1 (Or.inl hw1)
    exact (hh (by simpa using hvw1)).elim
  · have hpos : 0<q.length := by
      apply Classical.byContradiction
      intro hn
      have hy := hq.isY_of_zero hG hT hmax (by omega)
      have hh := (hy.support 1).mp ⟨w1,hw1,hvw1⟩
      exact (by decide : ¬YSupport 3 1) hh
    obtain ⟨k,hk0,hkl,w,hw,hkw⟩ := hq.extra_neighbor_propagates hG.2 hpos 1
      (Or.inl rfl) ⟨w1,hw1,hvw1⟩
    have he := hp.near_only_last hmin (q.getVert k) (hsub _ (q.getVert_mem_support k))
      w (Or.inr hw) hkw
    have hh := hq.induced.1.getVert_injOn hkl (show 0≤q.length by omega)
      (by simpa only [SimpleGraph.Walk.getVert_zero] using he)
    omega
  · exact Or.inl rfl
  · exact Or.inr rfl
  · obtain ⟨w,hw,hcw⟩ := hq.last_central
    have he := hp.near_only_last hmin c (hsub c q.end_mem_support) w (Or.inl hw) hcw
    have hlen : q.length=0 := hq.induced.1.getVert_injOn
      (show q.length≤q.length from le_rfl) (show 0≤q.length by omega)
      (by simpa only [SimpleGraph.Walk.getVert_length,SimpleGraph.Walk.getVert_zero] using he)
    exact (hp.last_notYminus (hq.isY_of_zero hG hT hmax hlen)).elim

end PathObstructionData
end HeptagramBagSystem
end TwoP3
