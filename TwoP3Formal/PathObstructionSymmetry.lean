import TwoP3Formal.PathObstructionTails
import TwoP3Formal.HeptagramRelabel

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

theorem ObstructionInternal.rotate {x : V} (hx : H.ObstructionInternal x) (r : Fin 7) :
    (H.rotate r).ObstructionInternal x := by
  refine ⟨hx.1,hx.2.1,?_⟩
  intro j hj
  have hv := hj.rotate (-r)
  exact hx.2.2 (j+r) (by simpa using hv)

theorem ObstructionInternal.reflect {x : V} (hx : H.ObstructionInternal x) :
    H.reflect.ObstructionInternal x := by
  refine ⟨hx.1,hx.2.1,?_⟩
  intro j hj
  exact hx.2.2 (-j) (by simpa using hj.reflect)

namespace PathObstructionData
variable {t : Fin 7} {u v : V} {p : G.Walk u v}

theorem rotate (hp : H.PathObstructionData t p) (r : Fin 7) :
    (H.rotate r).PathObstructionData (t-r) p := by
  refine ⟨hp.induced,hp.first_type.rotate r,?_,hp.last_outside,hp.last_noncomplete,?_,?_,?_⟩
  · intro k hk0 hkl
    exact (hp.internal k hk0 hkl).rotate r
  · rcases hp.last_near with hn | hn
    · left
      have hh := (H.meetsBag_rotate_iff r (t-1) v).mpr hn
      convert hh using 1 <;> ring
    · right
      have hh := (H.meetsBag_rotate_iff r (t+1) v).mpr hn
      convert hh using 1 <;> ring
  · intro hy
    have hh := hy.rotate (-r)
    apply hp.last_notYminus
    convert hh using 1 <;> simp only [rotate_bag,sub_neg_eq_add,sub_add_cancel] <;> ring
  · intro hy
    have hh := hy.rotate (-r)
    apply hp.last_notYplus
    convert hh using 1 <;> simp only [rotate_bag,sub_neg_eq_add,sub_add_cancel] <;> ring

theorem reflect (hp : H.PathObstructionData t p) :
    H.reflect.PathObstructionData (-t) p := by
  refine ⟨hp.induced,hp.first_type.reflect,?_,hp.last_outside,hp.last_noncomplete,?_,?_,?_⟩
  · intro k hk0 hkl
    exact (hp.internal k hk0 hkl).reflect
  · rcases hp.last_near with hn | hn
    · right
      have hh := (H.meetsBag_reflect_iff (t-1) v).mpr hn
      convert hh using 1 <;> ring
    · left
      have hh := (H.meetsBag_reflect_iff (t+1) v).mpr hn
      convert hh using 1 <;> ring
  · intro hy
    have hh := hy.reflect
    apply hp.last_notYplus
    convert hh using 1 <;> (try simp only [reflect_bag,neg_neg]) <;> ring
  · intro hy
    have hh := hy.reflect
    apply hp.last_notYminus
    convert hh using 1 <;> (try simp only [reflect_bag,neg_neg]) <;> ring

theorem IsMinimal.rotate {hp : H.PathObstructionData t p} (hmin : hp.IsMinimal) (r : Fin 7) :
    (hp.rotate r).IsMinimal := by
  intro s a b q hq
  have hh := hq.rotate (-r)
  have hh' : H.PathObstructionData (s+r) q := by simpa using hh
  exact hmin q hh'

theorem IsMinimal.reflect {hp : H.PathObstructionData t p} (hmin : hp.IsMinimal) :
    hp.reflect.IsMinimal := by
  intro s a b q hq
  have hh : H.PathObstructionData (-s) q := by simpa using hq.reflect
  exact hmin q hh

theorem reverse (hp : H.PathObstructionData t p)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {s : Fin 7} (hv : H.IsVVertex s v)
    (hun : H.MeetsBag u (s-1) ∨ H.MeetsBag u (s+1))
    (hne : t≠s-1 ∧ t≠s+1) : H.PathObstructionData s p.reverse := by
  refine ⟨hp.induced.reverse,hv,?_,hp.first_outside,hp.first_noncomplete,hun,?_,?_⟩
  · intro k hk0 hkl
    simp only [SimpleGraph.Walk.length_reverse] at hkl
    rw [SimpleGraph.Walk.getVert_reverse]
    exact hp.internal (p.length-k) (by omega) (by omega)
  · intro hy
    obtain ⟨c,S,hS⟩ := hp.first_type
    exact hne.1 (H.unique_tail_type hG.2 (H.noVConfinement hG hT hmax) hS
      (H.nil_isTail_of_Y u hp.first_outside (s-1) hy))
  · intro hy
    obtain ⟨c,S,hS⟩ := hp.first_type
    exact hne.2 (H.unique_tail_type hG.2 (H.noVConfinement hG hT hmax) hS
      (H.nil_isTail_of_Y u hp.first_outside (s+1) hy))

theorem IsMinimal.reverse {hp : H.PathObstructionData t p} (hmin : hp.IsMinimal)
    {s : Fin 7} (hr : H.PathObstructionData s p.reverse) : hr.IsMinimal := by
  intro j a b q hq
  simpa only [SimpleGraph.Walk.length_reverse] using hmin q hq

/-- Rotation and reflection reduce the last-tail argument without changing
the shortest-path problem or the maximal core. -/
theorem last_contained_tail_general (hp : H.PathObstructionData t p) (hmin : hp.IsMinimal)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal) :
    ∃s : Fin 7, ∃c : V, ∃q : G.Walk v c,
      H.IsTail s q ∧ ∀z∈q.support,z∈p.support := by
  have hp0 : (H.rotate t).PathObstructionData 0 p := by simpa using hp.rotate t
  have hm0 : hp0.IsMinimal := hmin.rotate t
  have hm : (H.rotate t).IsMaximal := hmax
  rcases hp0.last_near with hn | hn
  · have hpr : (H.rotate t).reflect.PathObstructionData 0 p := by simpa using hp0.reflect
    have hmr : hpr.IsMinimal := hm0.reflect
    have hn1 : (H.rotate t).reflect.MeetsBag v 1 := by
      have hh := ((H.rotate t).meetsBag_reflect_iff (0-1) v).mpr hn
      exact hh
    obtain ⟨s,c,q,hq,hsub⟩ := hpr.last_contained_tail hmr hG hT hm hn1
    have hqr : (H.rotate t).IsTail (-s) q := by simpa using hq.reflect
    have hqH : H.IsTail (-s+t) q := by simpa using hqr.rotate (-t)
    exact ⟨-s+t,c,q,hqH,hsub⟩
  · obtain ⟨s,c,q,hq,hsub⟩ := hp0.last_contained_tail hm0 hG hT hm hn
    have hqH : H.IsTail (s+t) q := by simpa using hq.rotate (-t)
    exact ⟨s+t,c,q,hqH,hsub⟩

theorem two_contained_tails {u v : V} {p : G.Walk u v}
    (hp : H.PathObstructionData 0 p) (hmin : hp.IsMinimal)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hv1 : H.MeetsBag v 1) :
    ∃s : Fin 7, (s=4 ∨ s=5) ∧ H.PathObstructionData s p.reverse ∧
      (∃a : V, ∃S : G.Walk u a, H.IsTail 0 S ∧ ∀z∈S.support,z∈p.support) ∧
      (∃b : V, ∃T : G.Walk v b, H.IsTail s T ∧ ∀z∈T.support,z∈p.support) := by
  obtain ⟨s,b,T,hTt,hTsub⟩ := hp.last_contained_tail hmin hG hT hmax hv1
  have hs := hp.last_tail_type hmin hG hT hmax hv1 hTt hTsub
  have hun : H.MeetsBag u (s-1) ∨ H.MeetsBag u (s+1) := by
    obtain ⟨a,Q,hQ⟩ := hp.first_type
    rcases hs with hs | hs
    · subst s
      exact Or.inl hQ.first_plus
    · subst s
      exact Or.inl hQ.first_minus
  have hne : (0 : Fin 7)≠s-1 ∧ (0 : Fin 7)≠s+1 := by
    rcases hs with rfl | rfl <;> decide
  have hr := hp.reverse hG hT hmax ⟨b,T,hTt⟩ hun hne
  obtain ⟨j,a,S,hS,hSsub⟩ := hr.last_contained_tail_general (hmin.reverse hr) hG hT hmax
  obtain ⟨a0,Q,hQ⟩ := hp.first_type
  have hj := H.unique_tail_type hG.2 (H.noVConfinement hG hT hmax) hS hQ
  subst j
  refine ⟨s,hs,hr,⟨a,S,hS,?_⟩,b,T,hTt,hTsub⟩
  intro z hz
  simpa only [SimpleGraph.Walk.support_reverse,List.mem_reverse] using hSsub z hz

theorem interior_confinement (hp : H.PathObstructionData t p)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hn : 2≤p.length) :
    ∃r : Fin 7, ∀w : H.carrier,
      (∃z∈pathInterior p,G.Adj z w) → ThreeConsecutive r (H.bag w) := by
  apply H.noVConfinement hG hT hmax (pathInterior p) (pathInterior_connected p hn)
  intro z hz
  obtain ⟨k,hk0,hkl,hkz⟩ := hz
  exact hkz ▸ hp.internal k hk0 hkl

theorem later_contained_tail_internal (hp : H.PathObstructionData t p)
    {s : Fin 7} {a : V} {S : G.Walk u a} (hS : H.IsTail s S)
    (hsub : ∀z∈S.support,z∈p.support)
    (hv : H.MeetsBag v (s-1) ∨ H.MeetsBag v (s+1))
    (k : ℕ) (hk0 : 0<k) (hkl : k≤S.length) : S.getVert k∈pathInterior p := by
  obtain ⟨n,hnz,hnl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
    (hsub _ (S.getVert_mem_support k))
  refine ⟨n,?_,?_,hnz⟩
  · by_contra hn
    have hn0 : n=0 := by omega
    subst n
    have hh := hS.induced.1.getVert_injOn (show 0≤S.length by omega) hkl
      (by simpa only [SimpleGraph.Walk.getVert_zero] using hnz)
    omega
  · by_contra hn
    have he : n=p.length := by omega
    subst n
    have hzv : S.getVert k=v := by simpa using hnz.symm
    rcases hv with ⟨w,hw,he⟩ | ⟨w,hw,he⟩
    · exact hS.miss_near k hkl w (Or.inl hw) (hzv.symm ▸ he)
    · exact hS.miss_near k hkl w (Or.inr hw) (hzv.symm ▸ he)

end PathObstructionData
end HeptagramBagSystem
end TwoP3
