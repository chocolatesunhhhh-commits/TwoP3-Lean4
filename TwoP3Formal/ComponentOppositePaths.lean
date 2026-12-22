import TwoP3Formal.PathObstructionTheorem
import TwoP3Formal.VTwoStepParity

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- A V-vertex has no path through non-V vertices to either near core bag. -/
theorem IsVVertex.no_near_core_path {t : Fin 7} {v : V}
    (hv : H.IsVVertex t v) (hblock : H.NonVNearPathObstruction)
    (w : H.carrier) (hw : H.bag w=t-1 ∨ H.bag w=t+1)
    (p : G.Walk v w.val) (hp : InducedWalk p)
    (hint : ∀k,0<k → k<p.length → H.ObstructionInternal (p.getVert k)) : False := by
  have hp0 : 0<p.length := by
    by_contra hh
    have he := p.eq_of_length_eq_zero (by omega)
    exact hv.outside (he ▸ w.property)
  by_cases hp1 : p.length=1
  · obtain ⟨z,q,hq⟩ := hv
    exact hq.miss_near 0 (Nat.zero_le _) w hw (by simpa using p.adj_of_length_eq_one hp1)
  have hp2 : 2≤p.length := by omega
  let q := p.take (p.length-1)
  have hq : InducedWalk q := hp.take _
  have hqV : ∀k,0<k → k≤q.length → H.ObstructionInternal (q.getVert k) := by
    intro k hk0 hkl
    have hkn : k≤p.length-1 := by
      simp only [q,walk_length_take] at hkl
      omega
    rw [show q.getVert k=p.getVert k from walk_getVert_take p _ k hkn]
    exact hint k hk0 (by omega)
  have hlast : G.Adj (p.getVert (p.length-1)) w := by
    have hh := p.adj_getVert_succ (show p.length-1<p.length by omega)
    simpa only [show p.length-1+1=p.length by omega,SimpleGraph.Walk.getVert_length] using hh
  apply hblock q hq hv hqV
  rcases hw with hw | hw
  · exact Or.inl ⟨w,hw,hlast⟩
  · exact Or.inr ⟨w,hw,hlast⟩

/-- An induced path between opposite core bags must meet a V-vertex. -/
theorem opposite_path_meets_V (hconf : NoVConfinement H)
    (a b : H.carrier) (hab : HeptaOpposite (H.bag a) (H.bag b))
    (p : G.Walk a.val b.val) (hp : InducedWalk p)
    (hout : ∀k,0<k → k<p.length →
      p.getVert k∉H.carrier ∧ ¬H.IsCompleteVertex (p.getVert k)) :
    ∃k,0<k ∧ k<p.length ∧ ∃t,H.IsVVertex t (p.getVert k) := by
  classical
  by_contra hn
  have hne : a.val≠b.val := by
    intro he
    have hh := congrArg H.bag (Subtype.ext he)
    rw [hh] at hab
    have hbad : ∀i : Fin 7,¬HeptaOpposite i i := by decide
    exact hbad _ hab
  have hnadj : ¬G.Adj a b := H.axioms.nonadjacent_of_opposite a b hab
  have hp2 : 2≤p.length := by
    have hn0 : p.length≠0 := fun he => hne (p.eq_of_length_eq_zero he)
    have hn1 : p.length≠1 := fun he => hnadj (p.adj_of_length_eq_one he)
    omega
  obtain ⟨r,hr⟩ := hconf (pathInterior p) (pathInterior_connected p hp2) (by
    rintro x ⟨k,hk0,hkl,hkx⟩
    refine ⟨hkx ▸ (hout k hk0 hkl).1,hkx ▸ (hout k hk0 hkl).2,?_⟩
    intro t ht
    exact hn ⟨k,hk0,hkl,t,hkx.symm ▸ ht⟩)
  have hra := hr a ⟨p.getVert 1,⟨1,by omega,by omega,rfl⟩,
    by simpa using (p.adj_getVert_succ (show 0<p.length by omega)).symm⟩
  have hrb := hr b ⟨p.getVert (p.length-1),⟨p.length-1,by omega,by omega,rfl⟩,
    by simpa only [show p.length-1+1=p.length by omega,SimpleGraph.Walk.getVert_length]
      using p.adj_getVert_succ (show p.length-1<p.length by omega)⟩
  have hbad : ∀r i j : Fin 7,ThreeConsecutive r i → ThreeConsecutive r j →
      HeptaOpposite i j → False := by decide
  exact hbad r _ _ hra hrb hab

/-- The first V-vertex on a central-to-opposite path has the central type.
This covers either a singleton type or a consecutive pair in the component. -/
theorem central_opposite_path_meets_type (hconf : NoVConfinement H)
    (hblock : H.NonVNearPathObstruction) (D : Set V) (t : Fin 7)
    (hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x)
    (htypes : ∀x∈D,∀j,H.IsVVertex j x → j=t ∨ j=t-1 ∨ j=t+1)
    (a b : H.carrier) (ha : H.bag a=t)
    (hb : H.bag b=t-3 ∨ H.bag b=t+3)
    (p : G.Walk a.val b.val) (hp : InducedWalk p) (hpD : InteriorIn p D) :
    ∃k,0<k ∧ k<p.length ∧ H.IsVVertex t (p.getVert k) := by
  classical
  have hab : HeptaOpposite (H.bag a) (H.bag b) := by
    rcases hb with hb | hb
    · exact Or.inr (by rw [ha,hb]; ring)
    · exact Or.inl (by rw [ha,hb])
  have hex := opposite_path_meets_V hconf a b hab p hp
    (fun k hk0 hkl => hout _ (hpD k hk0 hkl))
  let k := Nat.find hex
  obtain ⟨hk0,hkl,i,hi⟩ := Nat.find_spec hex
  change 0<k at hk0
  change k<p.length at hkl
  change H.IsVVertex i (p.getVert k) at hi
  let Q := (p.take k).reverse
  have hQ : InducedWalk Q := (hp.take k).reverse
  have hQl : Q.length=k := by simp [Q,walk_length_take,Nat.min_eq_left hkl.le]
  have hQint : ∀j,0<j → j<Q.length → H.ObstructionInternal (Q.getVert j) := by
    intro j hj0 hjl
    have hjk : j<k := by simpa [hQl] using hjl
    have hQj : Q.getVert j=p.getVert (k-j) := by
      simp only [Q,SimpleGraph.Walk.getVert_reverse,walk_length_take,Nat.min_eq_left hkl.le]
      exact walk_getVert_take p k (k-j) (by omega)
    rw [hQj]
    have hj0' : 0<k-j := by omega
    have hjl' : k-j<p.length := by omega
    refine ⟨(hout _ (hpD _ hj0' hjl')).1,(hout _ (hpD _ hj0' hjl')).2,?_⟩
    intro r hr
    have hmin : k≤k-j := Nat.find_min' hex ⟨hj0',hjl',r,hr⟩
    omega
  rcases htypes _ (hpD k hk0 hkl) i hi with hit | hit | hit
  · exact ⟨k,hk0,hkl,hit ▸ hi⟩
  · exact (hi.no_near_core_path hblock a (Or.inr (by rw [ha,hit]; ring)) Q hQ hQint).elim
  · exact (hi.no_near_core_path hblock a (Or.inl (by rw [ha,hit]; ring)) Q hQ hQint).elim

end HeptagramBagSystem
end TwoP3
