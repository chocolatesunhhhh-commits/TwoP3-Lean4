import TwoP3Formal.ConsecutiveComplete
import TwoP3Formal.VTwoStepParity

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- A non-V region seeing a near bag cannot contact a tail or its start. -/
theorem IsTail.separated_of_near_neighbor {t : Fin 7} {u z : V} {q : G.Walk u z}
    (hq : H.IsTail t q) (hblock : H.NonVNearPathObstruction)
    {X : Set V} (hX : (G.induce X).Connected)
    (hXV : ∀x∈X, x∉H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀j,¬H.IsVVertex j x)
    (w : H.carrier) (hw : H.bag w=t-1 ∨ H.bag w=t+1)
    (hwX : ∃x∈X,G.Adj x w) :
    ∀x∈X,∀y∈q.support,x≠y ∧ ¬G.Adj x y := by
  have hu : H.IsVVertex t u := ⟨z,q,hq⟩
  have bad (S : Set V) (hS : (G.induce S).Connected)
      (hSV : ∀s∈S,s∉H.carrier ∧ ¬H.IsCompleteVertex s ∧ ∀j,¬H.IsVVertex j s)
      (huS : ∃s∈S,G.Adj u s) (hwS : ∃s∈S,G.Adj s w) : False := by
    obtain ⟨s,hs,hsw⟩ := hwS
    exact H.nonV_region_misses_near hblock hS hSV hu huS s hs w hw hsw
  intro x hx y hy
  by_cases hyu : y=u
  · subst y
    exact ⟨fun he => (hXV x hx).2.2 t (he ▸ hu),
      fun he => bad X hX hXV ⟨x,hx,he.symm⟩ hwX⟩
  · obtain ⟨k,hky,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy
    have hk0 : 0<k := by
      by_contra hn
      have hk : k=0 := by omega
      exact hyu (by simpa [hk] using hky.symm)
    have hyR : y∈tailRegion q := ⟨k,hk0,hkl,hky⟩
    have hq0 : 0<q.length := by omega
    have hR := tailRegion_connected q hq0
    have hUV : ∀s∈X∪tailRegion q,s∉H.carrier ∧ ¬H.IsCompleteVertex s ∧
        ∀j,¬H.IsVVertex j s := by
      intro s hs
      exact hs.elim (hXV s) (hq.tailRegion_nonV s)
    have huR : ∃s∈X∪tailRegion q,G.Adj u s :=
      ⟨q.getVert 1,Or.inr ⟨1,by omega,by omega,rfl⟩,
        by simpa using q.adj_getVert_succ hq0⟩
    have hwR : ∃s∈X∪tailRegion q,G.Adj s w := by
      obtain ⟨s,hs,hsw⟩ := hwX
      exact ⟨s,Or.inl hs,hsw⟩
    constructor
    · intro he
      exact bad _ (SimpleGraph.induce_union_connected hX hR ⟨x,hx,he ▸ hyR⟩)
        hUV huR hwR
    · intro he
      exact bad _ (SimpleGraph.induce_connected_adj_union hX hR hx hyR he)
        hUV huR hwR

/-- Adjacent consecutive V-types exclude the extra forward bag at the first. -/
theorem IsTail.misses_forward_extra {t : Fin 7} {u s v z : V}
    {p : G.Walk u s} {q : G.Walk v z}
    (hp : H.IsTail t p) (hq : H.IsTail (t+1) q)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G))
    (hmax : H.IsMaximal) (huv : G.Adj u v)
    (w : H.carrier) (hw : H.bag w=t+2) : ¬G.Adj u w := by
  intro huw
  obtain ⟨a,ha,hva⟩ := hq.first_minus
  obtain ⟨c,hc,hac,hwc⟩ := H.axioms.common_neighbor t t (Or.inr (Or.inl rfl)) a w
    (by rw [ha]; ring) hw
  have huc : ¬G.Adj u c := by
    intro huc
    have hy := (show H.IsVVertex t u from ⟨s,p,hp⟩).isY_of_central_neighbor
      hG hT hmax ⟨c,hc,huc⟩
    have hs := (hy.support (t+2)).mp ⟨w,hw,huw⟩
    have hn : ¬YSupport t (t+2) := by fin_cases t <;> decide
    exact hn hs
  have hua : ¬G.Adj u a := by
    obtain ⟨r,hr,hmiss⟩ := hp.miss_one_two
    rcases hr with hr | hr
    · simpa using hmiss 0 (Nat.zero_le _) a (by rw [hr,ha]; ring)
    · exact False.elim (hmiss 0 (Nat.zero_le _) w (hw.trans hr.symm) (by simpa using huw))
  have hvc : ¬G.Adj v c := by
    simpa using hq.miss_near 0 (Nat.zero_le _) c (Or.inl (by rw [hc]; ring))
  have hvw : ¬G.Adj v w := by
    simpa using hq.miss_near 0 (Nat.zero_le _) w (Or.inr (by rw [hw]; ring))
  have haw : ¬G.Adj a w := H.axioms.nonadjacent_of_opposite a w
    (Or.inr (by rw [ha,hw]; fin_cases t <;> decide))
  exact hG.2.no_five_cycle u v a c w huv hva hac hwc.symm huw.symm
    hua huc hvc hvw haw

end HeptagramBagSystem
end TwoP3
