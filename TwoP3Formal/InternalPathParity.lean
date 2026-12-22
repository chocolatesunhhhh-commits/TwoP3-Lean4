import TwoP3Formal.SameTypeRegionParity

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

theorem two_step_paths_even_of_internal_nonV (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (hconf : NoVConfinement H)
    {t : Fin 7} {v : V} (hv : H.IsVVertex t v) (w : H.carrier)
    (hw : H.bag w = t - 2 ∨ H.bag w = t + 2)
    (p : G.Walk w.val v) (hp : InducedWalk p) (hnadj : ¬G.Adj w v)
    (hint : ∀ k, 0 < k → k < p.length → p.getVert k ∉ H.carrier ∧
      ¬H.IsCompleteVertex (p.getVert k) ∧ ∀ j, ¬H.IsVVertex j (p.getVert k)) :
    Even p.length := by
  have hn0 : p.length ≠ 0 := fun hh => hv.outside ((p.eq_of_length_eq_zero hh) ▸ w.property)
  have hn1 : p.length ≠ 1 := fun hh => hnadj (p.adj_of_length_eq_one hh)
  have hn : 2 ≤ p.length := by omega
  apply H.two_step_paths_even_of_confinement hG hconf (pathInterior_connected p hn)
    (X := pathInterior p) ?_ hv w hw hnadj p hp
    (fun k hk0 hkl => ⟨k, hk0, hkl, rfl⟩)
  rintro x ⟨k, hk0, hkl, rfl⟩
  exact hint k hk0 hkl

theorem same_type_paths_even_of_internal_nonV (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction)
    {t : Fin 7} {u v : V} (hu : H.IsVVertex t u) (hv : H.IsVVertex t v)
    (p : G.Walk u v) (hp : InducedWalk p) (hnadj : ¬G.Adj u v)
    (hint : ∀ k, 0 < k → k < p.length → p.getVert k ∉ H.carrier ∧
      ¬H.IsCompleteVertex (p.getVert k) ∧ ∀ j, ¬H.IsVVertex j (p.getVert k)) :
    Even p.length := by
  by_cases hn0 : p.length = 0
  · simp [hn0]
  have hn1 : p.length ≠ 1 := fun hh => hnadj (p.adj_of_length_eq_one hh)
  have hn : 2 ≤ p.length := by omega
  apply H.same_type_paths_even_of_nonV_region hG hconf hblock (pathInterior_connected p hn)
    (X := pathInterior p) ?_ hu hv hnadj p hp
    (fun k hk0 hkl => ⟨k, hk0, hkl, rfl⟩)
  rintro x ⟨k, hk0, hkl, rfl⟩
  exact hint k hk0 hkl

end HeptagramBagSystem
end TwoP3
