import TwoP3Formal.InternalPathParity
import TwoP3Formal.PathSegments

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

theorem even_offset_to_first_central_neighbor (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction)
    {u v : V} (p : G.Walk u v) (hp : InducedWalk p) {t : Fin 7}
    (z : H.carrier) (hz : H.bag z = t) (hzout : z.val ∉ p.support)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length)
    (hVi : H.IsVVertex t (p.getVert i)) (hAj : G.Adj z (p.getVert j))
    (hno : ∀ k, i ≤ k → k < j → ¬G.Adj z (p.getVert k))
    (hint : ∀ k, i < k → k ≤ j → p.getVert k ∉ H.carrier ∧
      ¬H.IsCompleteVertex (p.getVert k) ∧ ∀ r, ¬H.IsVVertex r (p.getVert k)) :
    Even (j - i) := by
  let q := walkSegment p i j hij
  have hql : q.length = j - i := walkSegment_length p i j hij hj
  have hq := hp.walkSegment i j hij hj
  let s := q.reverse.cons hAj
  have hs : InducedWalk s := by
    apply hq.reverse.cons hAj
    · intro hzmem
      apply hzout
      exact walkSegment_support_subset p i j hij z.val (by simpa using hzmem)
    · intro k hk0 hkl
      have hkl' : k ≤ j - i := by
        rw [SimpleGraph.Walk.length_reverse, hql] at hkl
        exact hkl
      rw [SimpleGraph.Walk.getVert_reverse, hql, walkSegment_getVert p i j hij _ (by omega)]
      exact hno _ (by omega) (by omega)
  have hsl : s.length = j - i + 1 := by simp [s, hql]
  have hodd := H.central_paths_odd_of_internal_nonV hG hconf hblock hVi z hz s hs (by
    intro k hk0 hkl
    have hkl' : k < j - i + 1 := by rwa [hsl] at hkl
    have hvert : s.getVert k = p.getVert (i + (j - i - (k - 1))) := by
      dsimp [s]
      rw [SimpleGraph.Walk.getVert_cons _ _ (by omega), SimpleGraph.Walk.getVert_reverse,
        hql, walkSegment_getVert p i j hij _ (by omega)]
    rw [hvert]
    exact hint _ (by omega) (by omega))
  rw [hsl] at hodd
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k, by omega⟩

theorem even_offset_from_last_central_neighbor (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction)
    {u v : V} (p : G.Walk u v) (hp : InducedWalk p) {t : Fin 7}
    (z : H.carrier) (hz : H.bag z = t) (hzout : z.val ∉ p.support)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length)
    (hVj : H.IsVVertex t (p.getVert j)) (hAi : G.Adj z (p.getVert i))
    (hno : ∀ k, i < k → k ≤ j → ¬G.Adj z (p.getVert k))
    (hint : ∀ k, i ≤ k → k < j → p.getVert k ∉ H.carrier ∧
      ¬H.IsCompleteVertex (p.getVert k) ∧ ∀ r, ¬H.IsVVertex r (p.getVert k)) :
    Even (j - i) := by
  let q := walkSegment p i j hij
  have hql : q.length = j - i := walkSegment_length p i j hij hj
  have hq := hp.walkSegment i j hij hj
  let s := q.cons hAi
  have hs : InducedWalk s := by
    apply hq.cons hAi
    · exact fun hzmem => hzout (walkSegment_support_subset p i j hij z.val hzmem)
    · intro k hk0 hkl
      have hkl' : k ≤ j - i := by rwa [hql] at hkl
      rw [walkSegment_getVert p i j hij k hkl']
      exact hno _ (by omega) (by omega)
  have hsl : s.length = j - i + 1 := by simp [s, hql]
  have hodd := H.central_paths_odd_of_internal_nonV hG hconf hblock hVj z hz s hs (by
    intro k hk0 hkl
    have hkl' : k < j - i + 1 := by rwa [hsl] at hkl
    have hvert : s.getVert k = p.getVert (i + (k - 1)) := by
      dsimp [s]
      rw [SimpleGraph.Walk.getVert_cons _ _ (by omega), walkSegment_getVert p i j hij _ (by omega)]
    rw [hvert]
    exact hint _ (by omega) (by omega))
  rw [hsl] at hodd
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k, by omega⟩

end HeptagramBagSystem
end TwoP3
