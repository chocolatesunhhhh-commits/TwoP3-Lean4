import TwoP3Formal.SameTypeParity

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

def centralNeighborSet (H : HeptagramBagSystem G) (t : Fin 7) (z : V) : Set V :=
  {x | ∃ hx : x ∈ H.carrier, H.bag ⟨x, hx⟩ = t ∧ G.Adj x z}

/-- The union of extended tails has even same-type path parity even when
the tails meet or have cross edges. A near-bag bridge is also allowed. -/
theorem even_paths_in_tail_region (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction)
    {t : Fin 7} {u v : V} (hu : H.IsVVertex t u) (hv : H.IsVVertex t v)
    (hnadj : ¬G.Adj u v) (z : H.carrier) (hz : H.bag z = t - 1)
    (U : Set V)
    (hU : ∀ x ∈ U, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀ j, ¬H.IsVVertex j x)
    (hmiss : ∀ x ∈ U, ∀ a : H.carrier,
      (H.bag a = t - 3 ∨ H.bag a = t - 1) → ¬G.Adj x a)
    (p : G.Walk u v) (hp : InducedWalk p)
    (hsup : ∀ x ∈ p.support, x = u ∨ x = v ∨
      x ∈ H.centralNeighborSet t z ∨ x = z.val ∨ x ∈ U) : Even p.length := by
  classical
  let P : Set V := {u, v}
  let C := H.centralNeighborSet t z
  let S := (P ∪ C) ∪ {z.val}
  let R := S ∪ U
  let label : V → Bool := fun x => decide (x ∈ C)
  have hPt (x : V) (hx : x ∈ P) : H.IsVVertex t x := by
    simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  have hPstable (x y : V) (hx : x ∈ P) (hy : y ∈ P) : ¬G.Adj x y := by
    simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact G.loopless _
    · exact hnadj
    · exact fun hh => hnadj hh.symm
    · exact G.loopless _
  have hzC : z.val ∉ C := by
    rintro ⟨hzW, hzt, _⟩
    have hh : t = t - 1 := hzt.symm.trans hz
    revert hh
    fin_cases t <;> decide
  have hzU : z.val ∉ U := fun hh => (hU z.val hh).1 z.property
  have hlabelP (x : V) (hx : x ∈ P) : label x = false := by
    have hxC : x ∉ C := fun hh => (hPt x hx).outside hh.choose
    simp [label, hxC]
  have hlabelC (x : V) (hx : x ∈ C) : label x = true := by simp [label, hx]
  have hlabelz : label z.val = false := by simp [label, hzC]
  have hlocal : ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → ∀ q : G.Walk x y,
      InducedWalk q → (∀ a ∈ q.support, a ∈ R) → InteriorOutside q S →
      (Even q.length ↔ label x = label y) := by
    intro x y hx hy q hq hqR hout
    have hqU : InteriorIn q U := by
      intro k hk0 hkl
      exact (hqR _ (q.getVert_mem_support k)).resolve_left (hout k hk0 hkl)
    have hqUr : InteriorIn q.reverse U := by
      intro k hk0 hkl
      have hkl' : k < q.length := by simpa using hkl
      rw [SimpleGraph.Walk.getVert_reverse]
      exact hqU (q.length - k) (by omega) (by omega)
    have noPZ (a : V) (ha : a ∈ P) (s : G.Walk a z.val) (hsU : InteriorIn s U) : False := by
      have hs0 : 0 < s.length := Nat.pos_of_ne_zero (fun hsz =>
        (hPt a ha).outside ((s.eq_of_length_eq_zero hsz).symm ▸ z.property))
      by_cases hs1 : s.length = 1
      · exact (hPt a ha).miss_near z (Or.inl hz) (s.adj_of_length_eq_one hs1)
      · have he := s.adj_getVert_succ (i := s.length - 1) (by omega)
        have he' : G.Adj (s.getVert (s.length - 1)) z.val := by
          simpa only [show s.length - 1 + 1 = s.length by omega,
            SimpleGraph.Walk.getVert_length] using he
        exact hmiss _ (hsU (s.length - 1) (by omega) (by omega)) z (Or.inr hz) he'
    rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
    · have heven := same_type_paths_even_of_missing_bags (hPt x hx) (hPt y hy) hG q hq
        (hPstable x y hx hy) (by
          intro k hkl
          by_cases hk0 : k = 0
          · subst k; simpa using (hPt x hx).outside
          by_cases hkn : k = q.length
          · subst k; simpa using (hPt y hy).outside
          · exact (hU _ (hqU k (by omega) (by omega))).1)
        (fun k hk0 hkl => hmiss _ (hqU k hk0 hkl))
      rw [hlabelP x hx, hlabelP y hy]
      simpa using heven
    · have hodd := H.central_paths_odd_of_internal_nonV hG hconf hblock (hPt x hx)
        ⟨y, hy.choose⟩ hy.choose_spec.1 q.reverse hq.reverse
        (fun k hk0 hkl => hU _ (hqUr k hk0 hkl))
      have ho : Odd q.length := by simpa using hodd
      rw [hlabelP x hx, hlabelC y hy]
      simpa using (Nat.not_even_iff_odd.mpr ho)
    · have hyz : y = z.val := hy
      subst y
      exact False.elim (noPZ x hx q hqU)
    · have ho := H.central_paths_odd_of_internal_nonV hG hconf hblock (hPt y hy)
        ⟨x, hx.choose⟩ hx.choose_spec.1 q hq (fun k hk0 hkl => hU _ (hqU k hk0 hkl))
      rw [hlabelC x hx, hlabelP y hy]
      simpa using (Nat.not_even_iff_odd.mpr ho)
    · have hnon := H.axioms.same_bag_nonadjacent ⟨x, hx.choose⟩ ⟨y, hy.choose⟩
        (hx.choose_spec.1.trans hy.choose_spec.1.symm)
      have heven := hG.even_of_external_common_neighbor q hq hnon z
        (not_mem_support_of_interior_avoids q hqU hzU
          (fun hh => hzC (hh.symm ▸ hx)) (fun hh => hzC (hh.symm ▸ hy)))
        hx.choose_spec.2.symm hy.choose_spec.2.symm
        (fun k hk0 hkl hh => hmiss _ (hqU k hk0 hkl) z (Or.inr hz) hh.symm)
      rw [hlabelC x hx, hlabelC y hy]
      simpa using heven
    · have hyz : y = z.val := hy
      subst y
      have hl := hq.length_eq_one_of_adj hx.choose_spec.2
      rw [hlabelC x hx, hlabelz]
      simp [hl]
    · have hxz : x = z.val := hx
      subst x
      exact False.elim (noPZ y hy q.reverse hqUr)
    · have hxz : x = z.val := hx
      subst x
      have hl := hq.length_eq_one_of_adj hy.choose_spec.2.symm
      rw [hlabelz, hlabelC y hy]
      simp [hl]
    · have hxz : x = z.val := hx
      have hyz : y = z.val := hy
      subst x
      subst y
      have hh := hq.1.getVert_injOn (show 0 ≤ q.length by omega)
        (show q.length ≤ q.length from le_rfl) (by simp)
      have hl : q.length = 0 := hh.symm
      simp [hl]
  have huP : u ∈ P := Or.inl rfl
  have hvP : v ∈ P := Or.inr rfl
  have hh := induced_path_parity_of_local hlocal (Or.inl (Or.inl huP))
    (Or.inl (Or.inl hvP)) p hp (by
      intro x hx
      rcases hsup x hx with hxu | hxv | hxC | hxz | hxU
      · exact Or.inl (Or.inl (Or.inl (Or.inl hxu)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hxv)))
      · exact Or.inl (Or.inl (Or.inr hxC))
      · exact Or.inl (Or.inr hxz)
      · exact Or.inr hxU)
  exact hh.mpr ((hlabelP u huP).trans (hlabelP v hvP).symm)

end HeptagramBagSystem
end TwoP3
