import TwoP3Formal.PathObstructionSymmetry

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem InducedWalk.mem_pathInterior_iff {u v : V} {p : G.Walk u v}
    (hp : InducedWalk p) (z : V) :
    z∈pathInterior p ↔ z∈p.support ∧ z≠u ∧ z≠v := by
  constructor
  · rintro ⟨k,hk0,hkl,hkz⟩
    refine ⟨hkz ▸ p.getVert_mem_support k,?_,?_⟩
    · intro he
      have hh := hp.1.getVert_injOn hkl.le (show 0≤p.length by omega)
        (by simpa only [SimpleGraph.Walk.getVert_zero] using hkz.trans he)
      omega
    · intro he
      have hh := hp.1.getVert_injOn hkl.le (show p.length≤p.length from le_rfl)
        (by simpa only [SimpleGraph.Walk.getVert_length] using hkz.trans he)
      omega
  · rintro ⟨hz,hzu,hzv⟩
    obtain ⟨k,hkz,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    refine ⟨k,?_,?_,hkz⟩
    · apply Classical.byContradiction
      intro hn
      have hk0 : k=0 := by omega
      subst k
      exact hzu (by simpa using hkz.symm)
    · apply Classical.byContradiction
      intro hn
      have he : k=p.length := by omega
      subst k
      exact hzv (by simpa using hkz.symm)

theorem pathInterior_reverse {u v : V} (p : G.Walk u v) :
    pathInterior p.reverse=pathInterior p := by
  ext z
  constructor
  · rintro ⟨k,hk0,hkl,hkz⟩
    simp only [SimpleGraph.Walk.length_reverse,SimpleGraph.Walk.getVert_reverse] at hkl hkz
    exact ⟨p.length-k,by omega,by omega,hkz⟩
  · rintro ⟨k,hk0,hkl,hkz⟩
    refine ⟨p.length-k,by omega,by simpa using show p.length-k<p.length by omega,?_⟩
    simp only [SimpleGraph.Walk.getVert_reverse]
    simpa only [Nat.sub_sub_self hkl.le] using hkz

namespace HeptagramBagSystem
namespace PathObstructionData
variable {H : HeptagramBagSystem G} {t : Fin 7} {u v : V} {p : G.Walk u v}

theorem reverse_near_misses_tailRegion (hp : H.PathObstructionData t p)
    {s : Fin 7} (hr : H.PathObstructionData s p.reverse) (hmr : hr.IsMinimal)
    (w : H.carrier) (hw : H.bag w=s-1 ∨ H.bag w=s+1) :
    ∀z∈tailRegion p,¬G.Adj z w := by
  intro z hz he
  obtain ⟨hzp,hzu⟩ := (hp.induced.mem_tailRegion_iff z).mp hz
  exact hr.right_miss_of_near hmr w hw z (by simpa using hzp) hzu he.symm

theorem extra_neighbor_in_interior (hp : H.PathObstructionData t p)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {s : Fin 7} {a : V} {S : G.Walk u a} (hS : H.IsTail s S)
    (hsub : ∀z∈S.support,z∈p.support)
    (hv : H.MeetsBag v (s-1) ∨ H.MeetsBag v (s+1))
    (r : Fin 7) (hrs : r=s-2 ∨ r=s+2) (hur : H.MeetsBag u r) :
    ∃z∈pathInterior p,H.MeetsBag z r := by
  have hpos : 0<S.length := by
    apply Classical.byContradiction
    intro hn
    have hy := hS.isY_of_zero hG hT hmax (by omega)
    have hys := (hy.support r).mp hur
    exact (show ∀s r : Fin 7,(r=s-2∨r=s+2)→¬YSupport s r from by decide) s r hrs hys
  obtain ⟨k,hk0,hkl,hkr⟩ := hS.extra_neighbor_propagates hG.2 hpos r hrs hur
  exact ⟨S.getVert k,hp.later_contained_tail_internal hS hsub hv k hk0 hkl,hkr⟩

theorem odd_of_common_neighbor_short (hp : H.PathObstructionData t p)
    (hG : OddHoleFree G) (ho : Odd p.length) (w : H.carrier)
    (hwu : G.Adj w u) (hwv : G.Adj w v)
    (hm : ∀z∈pathInterior p,¬G.Adj z w) : p.length=1 := by
  apply Classical.byContradiction
  intro hn
  have hlen : 2≤p.length := by have hh := hp.positive; omega
  have huv : ¬G.Adj u v := by
    intro he
    have hh := hp.induced.2 0 p.length (Nat.zero_le _) le_rfl
      (by simpa using he)
    omega
  have heven := hG.even_of_external_common_neighbor p hp.induced huv w
    (hp.core_not_support w) hwu hwv (by
      intro k hk0 hkl he
      exact hm (p.getVert k) ⟨k,hk0,hkl,rfl⟩ he.symm)
  exact (Nat.not_even_iff_odd.mpr ho) heven

/-- The second remaining tail type is impossible. The two central bags
cannot both meet the internal path, so an odd path would already be an edge. -/
theorem not_last_type_four {u v a b : V} {p : G.Walk u v}
    (hp : H.PathObstructionData 0 p) (hr : H.PathObstructionData 4 p.reverse)
    (hmin : hp.IsMinimal)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hv1 : H.MeetsBag v 1)
    (S : G.Walk u a) (hS : H.IsTail 0 S) (hSsub : ∀z∈S.support,z∈p.support)
    (T : G.Walk v b) (hTt : H.IsTail 4 T) (hTsub : ∀z∈T.support,z∈p.support) : False := by
  classical
  have hmr : hr.IsMinimal := hmin.reverse hr
  have hm35 (w : H.carrier) (hw : H.bag w=3 ∨ H.bag w=5) :=
    hp.reverse_near_misses_tailRegion hr hmr w hw
  obtain ⟨w1,hw1,hvw1⟩ := hv1
  obtain ⟨w3,hw3,huw3,hw1w3⟩ := hp.first_type.forward_neighbor w1 hw1
  change H.bag w3=3 at hw3
  have tips31 := hp.endAttachments hmin w3 w1 huw3 hvw1 (hm35 w3 (Or.inl hw3)) (Or.inr hw1)
  have hodd : Odd p.length := Nat.not_even_iff_odd.mp (fun he =>
    tips31.nonadjacent_of_even hp.induced hG.2 he hp.positive hw1w3.symm)
  have hu5 (w : H.carrier) (hw : H.bag w=5) : ¬G.Adj u w := by
    intro he
    obtain ⟨z,hzi,hzw⟩ := hp.extra_neighbor_in_interior hG hT hmax hS hSsub
      (Or.inr ⟨w1,hw1,hvw1⟩) 5 (Or.inl rfl) ⟨w,hw,he⟩
    obtain ⟨w',hw',hzw'⟩ := hzw
    have hzreg : z∈tailRegion p := by
      obtain ⟨k,hk0,hkl,hkz⟩ := hzi
      exact ⟨k,hk0,hkl.le,hkz⟩
    exact hm35 w' (Or.inr hw') z hzreg hzw'
  have hm5 (w : H.carrier) (hw : H.bag w=5) : ∀z∈p.support,¬G.Adj z w := by
    intro z hz
    by_cases he : z=u
    · exact he ▸ hu5 w hw
    exact hm35 w (Or.inr hw) z ((hp.induced.mem_tailRegion_iff z).mpr ⟨hz,he⟩)
  have hv6 (w : H.carrier) (hw : H.bag w=6) : ¬G.Adj v w := by
    intro he
    have hsub : ∀z∈T.support,z∈p.reverse.support := by intro z hz; simpa using hTsub z hz
    obtain ⟨z,hzi,hzw⟩ := hr.extra_neighbor_in_interior hG hT hmax hTt hsub
      (Or.inl ⟨w3,hw3,huw3⟩) 6 (Or.inr rfl) ⟨w,hw,he⟩
    rw [pathInterior_reverse] at hzi
    obtain ⟨w',hw',hzw'⟩ := hzw
    obtain ⟨k,hk0,hkl,hkz⟩ := hzi
    exact hp.earlier_misses_near hmin k hkl w' (Or.inl hw') (hkz.symm ▸ hzw')
  have hm6 (w : H.carrier) (hw : H.bag w=6) : ∀z∈p.support,¬G.Adj z w := by
    intro z hz
    by_cases he : z=v
    · exact he ▸ hv6 w hw
    intro hzw
    exact hp.right_miss_of_near hmin w (Or.inl hw) z hz he hzw.symm
  obtain ⟨w4,hw4,huw4⟩ := hS.first_minus
  change H.bag w4=4 at hw4
  obtain ⟨w0,hw0,hvw0⟩ := hTt.first_plus
  change H.bag w0=0 at hw0
  have hw4see : ∃z∈tailRegion p,G.Adj z w4 := by
    apply Classical.byContradiction
    intro hn
    have hm : ∀z∈tailRegion p,¬G.Adj z w4 := fun z hz he => hn ⟨z,hz,he⟩
    obtain ⟨w6,hw6,hw4w6,hw1w6⟩ := H.axioms.common_neighbor 6 6 (by decide) w4 w1 hw4 hw1
    have heven := (hp.endAttachments hmin w4 w1 huw4 hvw1 hm (Or.inr hw1)).even_of_common_neighbor
      hp.induced hG.2 (by intro he; have hh := congrArg H.bag (Subtype.ext he); rw [hw4,hw1] at hh; exact (by decide : (4:Fin 7)≠1) hh)
      (fun he => H.axioms.nonadjacent_of_opposite w1 w4 (by rw [hw1,hw4]; decide) he.symm)
      w6 (hp.core_not_support w6) hw4w6.symm hw1w6.symm (by intro z hz he; exact hm6 w6 hw6 z hz he.symm)
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  have hw0see : ∃z∈tailRegion p.reverse,G.Adj z w0 := by
    apply Classical.byContradiction
    intro hn
    have hm : ∀z∈tailRegion p.reverse,¬G.Adj z w0 := fun z hz he => hn ⟨z,hz,he⟩
    obtain ⟨w5,hw5,hw3w5,hw0w5⟩ := H.axioms.common_neighbor 5 5 (by decide) w3 w0 hw3 hw0
    have heven := (hr.endAttachments hmr w0 w3 hvw0 huw3 hm (Or.inl hw3)).even_of_common_neighbor
      hr.induced hG.2 (by intro he; have hh := congrArg H.bag (Subtype.ext he); rw [hw0,hw3] at hh; exact (by decide : (0:Fin 7)≠3) hh)
      (H.axioms.nonadjacent_of_opposite w0 w3 (by rw [hw0,hw3]; decide))
      w5 (hr.core_not_support w5) hw0w5.symm hw3w5.symm (by intro z hz he; exact hm5 w5 hw5 z (by simpa using hz) he.symm)
    exact (Nat.not_even_iff_odd.mpr hodd) (by simpa using heven)
  have hnotboth : (∀z∈pathInterior p,¬G.Adj z w0) ∨ (∀z∈pathInterior p,¬G.Adj z w4) := by
    apply Classical.byContradiction
    intro hn
    push_neg at hn
    obtain ⟨⟨z0,hz0,hz0w0⟩,z4,hz4,hz4w4⟩ := hn
    have hn2 : 2≤p.length := by obtain ⟨k,hk0,hkl,_⟩ := hz0; omega
    obtain ⟨r,hrc⟩ := hp.interior_confinement hG hT hmax hn2
    have hrc0 : ThreeConsecutive r 0 := hw0 ▸ hrc w0 ⟨z0,hz0,hz0w0⟩
    have hrc4 : ThreeConsecutive r 4 := hw4 ▸ hrc w4 ⟨z4,hz4,hz4w4⟩
    exact (show ∀r:Fin 7,ThreeConsecutive r 0→¬ThreeConsecutive r 4 from by decide) r hrc0 hrc4
  have hlen : p.length=1 := by
    rcases hnotboth with hm0 | hm4
    · obtain ⟨z,hz,he⟩ := hw0see
      have hz' := (hr.induced.mem_tailRegion_iff z).mp hz
      have hzu : z=u := by
        apply Classical.byContradiction
        intro hn
        exact hm0 z ((hp.induced.mem_pathInterior_iff z).mpr ⟨by simpa using hz'.1,hn,hz'.2⟩) he
      exact hp.odd_of_common_neighbor_short hG.2 hodd w0 (hzu ▸ he.symm) hvw0.symm hm0
    · obtain ⟨z,hz,he⟩ := hw4see
      have hz' := (hp.induced.mem_tailRegion_iff z).mp hz
      have hzv : z=v := by
        apply Classical.byContradiction
        intro hn
        exact hm4 z ((hp.induced.mem_pathInterior_iff z).mpr ⟨hz'.1,hz'.2,hn⟩) he
      exact hp.odd_of_common_neighbor_short hG.2 hodd w4 huw4.symm (hzv ▸ he.symm) hm4
  have huw0 : G.Adj u w0 := by
    obtain ⟨z,hz,he⟩ := hw0see
    have hz' := (hr.induced.mem_tailRegion_iff z).mp hz
    obtain ⟨k,hkz,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (by simpa using hz'.1 : z∈p.support)
    have hk0 : k=0 := by
      apply Classical.byContradiction
      intro hn
      have hk1 : k=p.length := by omega
      subst k
      exact hz'.2 (by simpa using hkz.symm)
    subst k
    have hh : G.Adj (p.getVert 0) w0 := hkz.symm ▸ he
    simpa using hh
  have hvw4 : G.Adj v w4 := by
    obtain ⟨z,hz,he⟩ := hw4see
    have hz' := (hp.induced.mem_tailRegion_iff z).mp hz
    obtain ⟨k,hkz,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz'.1
    have hke : k=p.length := by
      apply Classical.byContradiction
      intro hn
      have hk0 : k=0 := by omega
      subst k
      exact hz'.2 (by simpa using hkz.symm)
    subst k
    have hh : G.Adj (p.getVert p.length) w4 := hkz.symm ▸ he
    simpa using hh
  have hyu := hp.first_type.isY_of_central_neighbor hG hT hmax ⟨w0,hw0,huw0⟩
  have hyv := hr.first_type.isY_of_central_neighbor hG hT hmax ⟨w4,hw4,hvw4⟩
  have huv : G.Adj u v := by
    have hh : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (show 0<p.length by omega)
    simpa only [show 1=p.length by omega,SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length] using hh
  exact H.not_adjacent_two_Y hG.2 hmax hp.first_outside hp.last_outside hyu hyv huv

end PathObstructionData
end HeptagramBagSystem
end TwoP3
