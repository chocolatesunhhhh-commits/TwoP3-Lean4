import TwoP3Formal.TypePathRestriction
import TwoP3Formal.AdjacentTypeRegions

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

 theorem inducedWalk_nil (u : V) : InducedWalk (.nil : G.Walk u u) := by
  refine ⟨by simp,?_⟩
  intro i j hi hj he
  simp only [SimpleGraph.Walk.length_nil] at hi hj
  have hi0 : i=0 := by omega
  have hj0 : j=0 := by omega
  simp [hi0,hj0] at he

 theorem inducedWalk_edge {u v : V} (he : G.Adj u v) :
    InducedWalk (.cons he .nil : G.Walk u v) := by
  apply inducedWalk_of_shortest
  intro q
  have hn : q.length≠0 := fun hh => he.ne (q.eq_of_length_eq_zero hh)
  simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil]
  omega

namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

 theorem VTypePathRestriction.nonadjacent (h : H.VTypePathRestriction)
    {t j : Fin 7} {u v : V} (hu : H.IsVVertex t u) (hv : H.IsVVertex j v)
    (hj : ¬(j=t ∨ j=t-1 ∨ j=t+1)) : ¬G.Adj u v := by
  intro he
  apply hj
  exact h (.cons he .nil) (inducedWalk_edge he) hu hv
    (by intro k hk0 hkl; simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil] at hkl; omega)

 theorem VTypePathRestriction.ne (h : H.VTypePathRestriction)
    {t j : Fin 7} {u v : V} (hu : H.IsVVertex t u) (hv : H.IsVVertex j v)
    (hj : ¬(j=t ∨ j=t-1 ∨ j=t+1)) : u≠v := by
  intro he
  subst v
  exact hj (h .nil (inducedWalk_nil u) hu hv (by intro k hk0 hkl; simp at hkl))

/-- A nonconsecutive V-type cannot meet or touch the tail of another type. -/
 theorem IsTail.nonconsecutive_start_separated {t j : Fin 7} {u v z : V}
    {q : G.Walk v z} (hu : H.IsVVertex t u) (hq : H.IsTail j q)
    (h : H.VTypePathRestriction) (hj : ¬(j=t ∨ j=t-1 ∨ j=t+1)) :
    ∀x∈q.support,u≠x ∧ ¬G.Adj u x := by
  have hv : H.IsVVertex j v := ⟨z,q,hq⟩
  intro x hx
  by_cases hxv : x=v
  · subst x
    exact ⟨h.ne hu hv hj,h.nonadjacent hu hv hj⟩
  · obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hk0 : 0<k := by
      by_contra hn
      have hk : k=0 := by omega
      exact hxv (by simpa [hk] using hkx.symm)
    have hxR : x∈tailRegion q := ⟨k,hk0,hkl,hkx⟩
    refine ⟨fun he => (hq.tailRegion_nonV x hxR).2.2 t (he ▸ hu),?_⟩
    intro hux
    have hq0 : 0<q.length := by omega
    obtain ⟨P,hP,hPR⟩ := induced_path_through_connected (tailRegion q)
      (tailRegion_connected q hq0).preconnected ⟨x,hxR,hux⟩
      ⟨q.getVert 1,⟨1,by omega,by omega,rfl⟩,by simpa using q.adj_getVert_succ hq0⟩
    exact hj (h P hP hu hv (fun k hk0 hkl => hq.tailRegion_nonV _ (hPR k hk0 hkl)))

end HeptagramBagSystem
end TwoP3
