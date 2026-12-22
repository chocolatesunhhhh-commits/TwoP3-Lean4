import TwoP3Formal.TailUnionParity

/-! The same-type parity claim in the proof of Lemma n7.9. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

private theorem opposite_not_in_three : ∀ r t : Fin 7,
    ThreeConsecutive r (t - 3) → ThreeConsecutive r t → False := by decide +kernel

/-- Same-type nonadjacent V-vertices are joined only by even induced paths
whose interior lies in a connected non-V region. The comparison path is
constructed from their actual tails, including all possible cross edges. -/
theorem same_type_paths_even_of_nonV_region (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction)
    {X : Set V} (hX : (G.induce X).Connected)
    (hXV : ∀ x ∈ X, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀ j, ¬H.IsVVertex j x)
    {t : Fin 7} {u v : V} (hu : H.IsVVertex t u) (hv : H.IsVVertex t v)
    (hnadj : ¬G.Adj u v) (p : G.Walk u v) (hp : InducedWalk p)
    (hpX : InteriorIn p X) : Even p.length := by
  classical
  by_contra hneven
  have hp2 : 2 ≤ p.length := by
    have hn0 : p.length ≠ 0 := fun hh => hneven (by simp [hh])
    have hn1 : p.length ≠ 1 := fun hh => hnadj (p.adj_of_length_eq_one hh)
    omega
  have huv : u ≠ v := by
    intro heq
    have hh := hp.1.getVert_injOn (show 0 ≤ p.length by omega)
      (show p.length ≤ p.length from le_rfl) (by simpa using heq)
    omega
  have huX : ∃ x ∈ X, G.Adj u x := by
    refine ⟨p.getVert 1, hpX 1 (by omega) (by omega), ?_⟩
    simpa only [SimpleGraph.Walk.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
  have hXnear := H.nonV_region_misses_near hblock hX hXV hu huX
  have hseen : ∃ a : H.carrier, H.bag a = t - 3 ∧ ∃ x ∈ X, G.Adj x a := by
    by_contra hseen
    apply hneven
    apply same_type_paths_even_of_missing_bags hu hv hG p hp hnadj
    · intro k hkl
      by_cases hk0 : k = 0
      · subst k; simpa using hu.outside
      by_cases hkn : k = p.length
      · subst k; simpa using hv.outside
      · exact (hXV _ (hpX k (by omega) (by omega))).1
    · intro k hk0 hkl a ha hka
      rcases ha with ha | ha
      · exact hseen ⟨a, ha, p.getVert k, hpX k hk0 hkl, hka⟩
      · exact hXnear _ (hpX k hk0 hkl) a (Or.inl ha) hka
  obtain ⟨a, ha, haX⟩ := hseen
  have hXcentral : ∀ x ∈ X, ∀ c : H.carrier, H.bag c = t → ¬G.Adj x c := by
    obtain ⟨r, hr⟩ := hconf X hX hXV
    intro x hx c hc hxc
    apply opposite_not_in_three r t
    · simpa only [ha] using hr a haX
    · simpa only [hc] using hr c ⟨x, hx, hxc⟩
  have hXtail {s e : V} {q : G.Walk s e} (hq : H.IsTail t q) :
      ∀ x ∈ X, ∀ y ∈ tailRegion q, x ≠ y ∧ ¬G.Adj x y := by
    intro x hx y hy
    have hqpos : 0 < q.length := by obtain ⟨k, hk0, hkl, _⟩ := hy; omega
    obtain ⟨c, hc, hec⟩ := hq.last_central
    have hac : HeptaOpposite (H.bag a) (H.bag c) := by
      rw [ha, hc]; fin_cases t <;> decide
    exact H.nonV_regions_separated_of_opposite_neighbors hconf hX
      (tailRegion_connected q hqpos) hXV hq.tailRegion_nonV a c hac haX
      ⟨e, ⟨q.length, hqpos, le_rfl, by simp⟩, hec⟩ x hx y hy
  obtain ⟨uEnd, pu, hpu⟩ := hu
  obtain ⟨vEnd, pv, hpv⟩ := hv
  have huV : H.IsVVertex t u := ⟨uEnd, pu, hpu⟩
  have hvV : H.IsVVertex t v := ⟨vEnd, pv, hpv⟩
  obtain ⟨cu, hcu, huc⟩ := hpu.last_central
  obtain ⟨cv, hcv, hvc⟩ := hpv.last_central
  obtain ⟨z, hz⟩ := H.axioms.bag_surjective (t - 1)
  have hcuz : G.Adj cu z := hpu.central_complete cu z hcu huc (Or.inr (Or.inl hz))
  have hcvz : G.Adj cv z := hpv.central_complete cv z hcv hvc (Or.inr (Or.inl hz))
  let Qu := hpu.extendedCentralPath cu huc
  let Qv := hpv.extendedCentralPath cv hvc
  let bridge : G.Walk cu.val cv.val := .cons hcuz (.cons hcvz.symm .nil)
  let L := Qu.append (bridge.append Qv.reverse)
  let U := tailRegion pu ∪ tailRegion pv
  have hU : ∀ x ∈ U, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀ j, ¬H.IsVVertex j x := by
    intro x hx
    exact hx.elim (hpu.tailRegion_nonV x) (hpv.tailRegion_nonV x)
  have hUmiss : ∀ x ∈ U, ∀ b : H.carrier,
      (H.bag b = t - 3 ∨ H.bag b = t - 1) → ¬G.Adj x b := by
    intro x hx b hb
    rcases hx with hx | hx
    · obtain ⟨k, hk0, hkl, rfl⟩ := hx
      exact hb.elim (fun hb => hpu.later_miss_opposite k hk0 hkl b (Or.inl hb))
        (fun hb => hpu.miss_near k hkl b (Or.inl hb))
    · obtain ⟨k, hk0, hkl, rfl⟩ := hx
      exact hb.elim (fun hb => hpv.later_miss_opposite k hk0 hkl b (Or.inl hb))
        (fun hb => hpv.miss_near k hkl b (Or.inl hb))
  have hXU : ∀ x ∈ X, ∀ y ∈ U, x ≠ y ∧ ¬G.Adj x y := by
    intro x hx y hy
    exact hy.elim (hXtail hpu x hx y) (hXtail hpv x hx y)
  have extSup {s e : V} {q : G.Walk s e} (hq : H.IsTail t q)
      (c : H.carrier) (hec : G.Adj e c) (x : V)
      (hx : x ∈ (hq.extendedCentralPath c hec).support) :
      x = s ∨ x = c.val ∨ x ∈ tailRegion q := by
    have hm : x = c.val ∨ x ∈ q.support := by
      simpa only [IsTail.extendedCentralPath, SimpleGraph.Walk.support_reverse,
        SimpleGraph.Walk.support_cons, List.mem_reverse, List.mem_cons] using hx
    rcases hm with hxc | hxq
    · exact Or.inr (Or.inl hxc)
    · obtain ⟨k, hkx, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxq
      by_cases hk0 : k = 0
      · subst k; exact Or.inl (by simpa using hkx.symm)
      · exact Or.inr (Or.inr ⟨k, by omega, hkl, hkx⟩)
  have hcuC : cu.val ∈ H.centralNeighborSet t z := ⟨cu.property, hcu, hcuz⟩
  have hcvC : cv.val ∈ H.centralNeighborSet t z := ⟨cv.property, hcv, hcvz⟩
  have hLsup : ∀ x ∈ L.support, x = u ∨ x = v ∨
      x ∈ H.centralNeighborSet t z ∨ x = z.val ∨ x ∈ U := by
    intro x hx
    simp only [L, SimpleGraph.Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx | hx
    · rcases extSup hpu cu huc x hx with hxu | hxcu | hxpu
      · exact Or.inl hxu
      · exact Or.inr (Or.inr (Or.inl (hxcu.symm ▸ hcuC)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hxpu))))
    · have hm : x = cu.val ∨ x = z.val ∨ x = cv.val := by
        simpa [bridge] using hx
      rcases hm with hxc | hxz | hxc
      · exact Or.inr (Or.inr (Or.inl (hxc.symm ▸ hcuC)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hxz)))
      · exact Or.inr (Or.inr (Or.inl (hxc.symm ▸ hcvC)))
    · have hx' : x ∈ Qv.support := by simpa using hx
      rcases extSup hpv cv hvc x hx' with hxv | hxcv | hxpv
      · exact Or.inr (Or.inl hxv)
      · exact Or.inr (Or.inr (Or.inl (hxcv.symm ▸ hcvC)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hxpv))))
  obtain ⟨s, hs, hsL⟩ := induced_path_in_support L
  have hsSup := fun x hx => hLsup x (hsL x hx)
  have hsEven := H.even_paths_in_tail_region hG hconf hblock huV hvV hnadj z hz U hU hUmiss
    s hs hsSup
  have hsep : SeparatedInteriors p s := by
    intro i j hi0 hil hj0 hjl
    have hiX := hpX i hi0 hil
    rcases hsSup _ (s.getVert_mem_support j) with hju | hjv | hjC | hjz | hjU
    · have hh := (hs.1.getVert_eq_start_iff hjl.le).mp hju
      omega
    · have hh := (hs.1.getVert_eq_end_iff hjl.le).mp hjv
      omega
    · exact ⟨fun hh => (hXV _ hiX).1 (hh.symm ▸ hjC.choose),
        hXcentral _ hiX ⟨s.getVert j, hjC.choose⟩ hjC.choose_spec.1⟩
    · refine ⟨fun hh => (hXV _ hiX).1 ((hh.trans hjz).symm ▸ z.property), ?_⟩
      rw [hjz]
      exact hXnear _ hiX z (Or.inl hz)
    · exact hXU _ hiX _ hjU
  exact hneven ((hG.paths_same_parity huv hnadj p s hp hs hsep).mpr hsEven)

end HeptagramBagSystem
end TwoP3
