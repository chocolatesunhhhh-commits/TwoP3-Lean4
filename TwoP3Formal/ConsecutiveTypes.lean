import TwoP3Formal.VPathParity
import TwoP3Formal.PathBridges

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

/-- Adjacent-type path obstruction excludes contact with the other tail's suffix. -/
theorem IsTail.no_contact_noninitial {H : HeptagramBagSystem G} {t j : Fin 7}
    {u s v w : V} {p : G.Walk u s} {q : G.Walk v w}
    (hp : H.IsTail t p) (hq : H.IsTail j q) (hblock : H.NonVNearPathObstruction)
    (hj : j=t-1 ∨ j=t+1) :
    ∀ x ∈ p.support, ∀ y ∈ tailRegion q, x ≠ y ∧ ¬G.Adj x y := by
  intro x hx y hy
  have hq0 : 0 < q.length := by obtain ⟨k,hk0,hkl,_⟩ := hy; omega
  have hqconn := tailRegion_connected q hq0
  obtain ⟨a, ha, hwa⟩ := hq.last_central
  have hwa' : H.bag a=t-1 ∨ H.bag a=t+1 := hj.elim
    (fun hh => Or.inl (ha.trans hh)) (fun hh => Or.inr (ha.trans hh))
  have hwmem : w ∈ tailRegion q := ⟨q.length,hq0,le_rfl,by simp⟩
  have hu : H.IsVVertex t u := ⟨s,p,hp⟩
  by_cases hxu : x=u
  · subst x
    constructor
    · intro he
      exact (hq.tailRegion_nonV y hy).2.2 t (he ▸ hu)
    · intro hadj
      exact H.nonV_region_misses_near hblock hqconn hq.tailRegion_nonV hu
        ⟨y,hy,hadj⟩ w hwmem a hwa' hwa
  · obtain ⟨k, hkx, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hk0 : 0 < k := by
      by_contra hh
      have hk : k=0 := by omega
      exact hxu (by simpa [hk] using hkx.symm)
    have hxm : x ∈ tailRegion p := ⟨k,hk0,hkl,hkx⟩
    have hp0 : 0 < p.length := by omega
    have hpconn := tailRegion_connected p hp0
    have impossible (hconn : (G.induce (tailRegion p ∪ tailRegion q)).Connected) : False := by
      have hnv : ∀ z∈tailRegion p ∪ tailRegion q, z∉H.carrier ∧
          ¬H.IsCompleteVertex z ∧ ∀i,¬H.IsVVertex i z := by
        intro z hz
        exact hz.elim (hp.tailRegion_nonV z) (hq.tailRegion_nonV z)
      have hadj : G.Adj u (p.getVert 1) := by simpa using p.adj_getVert_succ hp0
      exact H.nonV_region_misses_near hblock hconn hnv hu
        ⟨p.getVert 1,Or.inl ⟨1,by omega,by omega,rfl⟩,hadj⟩
        w (Or.inr hwmem) a hwa' hwa
    constructor
    · intro he
      exact impossible (SimpleGraph.induce_union_connected hpconn hqconn
        ⟨x,hxm,by rwa [he]⟩)
    · intro hadj
      exact impossible (SimpleGraph.induce_connected_adj_union hpconn hqconn hxm hy hadj)

/-- Consecutive V-types are adjacent, from the preceding path lemmas. -/
theorem IsTail.consecutive_adjacent {H : HeptagramBagSystem G} {t : Fin 7}
    {u s v w : V} {p : G.Walk u s} {q : G.Walk v w}
    (hp : H.IsTail t p) (hq : H.IsTail (t+1) q)
    (hG : OddHoleFree G) (hconf : NoVConfinement H)
    (hblock : H.NonVNearPathObstruction) : G.Adj u v := by
  classical
  by_contra hnuv
  have huv : u ≠ v := by
    intro he
    subst v
    have he := H.unique_tail_type hG hconf hp hq
    have hn : t≠t+1 := by fin_cases t <;> decide
    exact hn he
  have hsep : ∀ x∈p.support, ∀y∈q.support, x≠y ∧ ¬G.Adj x y := by
    intro x hx y hy
    by_cases hyv : y=v
    · subst y
      by_cases hxu : x=u
      · subst x; exact ⟨huv,hnuv⟩
      · obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
        have hk0 : 0<k := by
          by_contra hh
          have hk : k=0 := by omega
          exact hxu (by simpa [hk] using hkx.symm)
        have hh := hq.no_contact_noninitial hp hblock (Or.inl (by ring))
          v q.start_mem_support x ⟨k,hk0,hkl,hkx⟩
        exact ⟨Ne.symm hh.1,fun he => hh.2 he.symm⟩
    · obtain ⟨k,hky,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy
      have hk0 : 0<k := by
        by_contra hh
        have hk : k=0 := by omega
        exact hyv (by simpa [hk] using hky.symm)
      exact hp.no_contact_noninitial hq hblock (Or.inr rfl) x hx y ⟨k,hk0,hkl,hky⟩
  obtain ⟨a,ha,hsa⟩ := hp.last_central
  obtain ⟨b,hb,hwb⟩ := hq.last_central
  have hab : G.Adj a b := hp.central_complete a b ha hsa (Or.inr (Or.inr (Or.inl hb)))
  have hAP : ∀x∈p.support, x≠s → ¬G.Adj a x := by
    intro x hx hxs he
    obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hk : k<p.length := by
      by_contra hh
      have hk : k=p.length := by omega
      exact hxs (by simpa [hk] using hkx.symm)
    exact hp.earlier_miss_central k hk a ha (hkx.symm ▸ he.symm)
  have hAQ : ∀x∈q.support, ¬G.Adj a x := by
    intro x hx he
    obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact hq.miss_near k hkl a (Or.inl (by rw [ha]; ring)) (hkx.symm ▸ he.symm)
  have hBP : ∀x∈p.support, ¬G.Adj b x := by
    intro x hx he
    obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact hp.miss_near k hkl b (Or.inr hb) (hkx.symm ▸ he.symm)
  have hBQ : ∀x∈q.support, x≠w → ¬G.Adj b x := by
    intro x hx hxw he
    obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hk : k<q.length := by
      by_contra hh
      have hk : k=q.length := by omega
      exact hxw (by simpa [hk] using hkx.symm)
    exact hq.earlier_miss_central k hk b hb (hkx.symm ▸ he.symm)
  obtain ⟨R,hR,hRl,hRs⟩ := induced_three_edge_bridge p q hp.induced hq.induced a b
    hsa hab hwb.symm (hp.core_not_mem_support a) (hq.core_not_mem_support a)
    (hp.core_not_mem_support b) (hq.core_not_mem_support b) hAP hAQ hBP hBQ hsep
  obtain ⟨z,hz,huz,hvz⟩ := hp.consecutive_common_neighbor hq
  have hza : z.val≠a.val := by
    intro he
    have hh := congrArg H.bag (Subtype.ext he)
    rw [hz,ha] at hh
    fin_cases t <;> contradiction
  have hzb : z.val≠b.val := by
    intro he
    have hh := congrArg H.bag (Subtype.ext he)
    rw [hz,hb] at hh
    fin_cases t <;> contradiction
  have hzR : z.val∉R.support := by
    intro hmem
    rcases hRs z hmem with hh | hh | hh | hh
    · exact hp.core_not_mem_support z hh
    · exact hq.core_not_mem_support z hh
    · exact hza hh
    · exact hzb hh
  have hzmiss : ∀ i : ℕ, 0 < i → i < R.length → ¬G.Adj z (R.getVert i) := by
    intro i hi0 hil he
    have hxne : R.getVert i≠u ∧ R.getVert i≠v := by
      constructor
      · intro h
        have hh := hR.1.getVert_injOn hil.le (show 0≤R.length by omega)
          (show R.getVert i=R.getVert 0 by simpa using h)
        omega
      · intro h
        have hh := hR.1.getVert_injOn hil.le (show R.length≤R.length from le_rfl)
          (show R.getVert i=R.getVert R.length by simpa using h)
        omega
    rcases hRs _ (R.getVert_mem_support i) with hx | hx | hx | hx
    · obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
      have hk0 : 0<k := by
        by_contra hh
        have hk : k=0 := by omega
        exact hxne.1 (by simpa [hk] using hkx.symm)
      exact hp.later_miss_opposite k hk0 hkl z (Or.inl hz) (hkx.symm ▸ he.symm)
    · obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
      have hk0 : 0<k := by
        by_contra hh
        have hk : k=0 := by omega
        exact hxne.2 (by simpa [hk] using hkx.symm)
      exact hq.later_miss_opposite k hk0 hkl z
        (Or.inr (by rw [hz]; fin_cases t <;> decide)) (hkx.symm ▸ he.symm)
    · exact H.axioms.opposite_nonadjacent z a (by rw [ha,hz]; ring)
        (show G.Adj z.val a.val from hx ▸ he)
    · exact H.axioms.opposite_nonadjacent b z
        (by rw [hb,hz]; fin_cases t <;> decide)
        (show G.Adj b.val z.val from hx ▸ he.symm)
  have heven := hG.even_of_external_common_neighbor R hR hnuv z hzR huz.symm hvz.symm hzmiss
  obtain ⟨i,hi⟩ := hp.even_length
  obtain ⟨j,hj⟩ := hq.even_length
  obtain ⟨l,hl⟩ := heven
  omega

end HeptagramBagSystem
end TwoP3
