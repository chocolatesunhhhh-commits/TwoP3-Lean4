import TwoP3Formal.VPathParity

/-!
# Paths from the two-step bags to a V-vertex

Lemma n7.6 follows from the tail definition, the neighborhood lemma 6.6,
and connected non-V confinement. In the nontrivial case an alternate path
is extracted from an actual tail; its interior is proved disjoint and
anticomplete to the given region before the two-path hole argument is used.
-/

namespace TwoP3
open SimpleGraph FullHeptagram
variable {V : Type*} {G : SimpleGraph V}

theorem not_mem_support_of_interior_avoids {u v a : V} {R : Set V}
    (p : G.Walk u v) (hpR : InteriorIn p R) (haR : a ∉ R)
    (hau : a ≠ u) (hav : a ≠ v) : a ∉ p.support := by
  intro ha
  obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha
  by_cases hk0 : k = 0
  · subst k
    exact hau (by simpa using hk.symm)
  by_cases hkn : k = p.length
  · subst k
    exact hav (by simpa using hk.symm)
  · exact haR (hk ▸ hpR k (by omega) (by omega))

namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

private theorem three_consecutive_not_opposite : ∀ r i j : Fin 7,
    ThreeConsecutive r i → ThreeConsecutive r j → HeptaOpposite i j → False := by
  decide +kernel

/-- Two connected non-V regions seeing opposite core bags must be disjoint
and anticomplete, since their connected union would violate confinement. -/
theorem nonV_regions_separated_of_opposite_neighbors (H : HeptagramBagSystem G)
    (hconf : NoVConfinement H) {X Y : Set V}
    (hX : (G.induce X).Connected) (hY : (G.induce Y).Connected)
    (hXV : ∀ x ∈ X, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀ j, ¬H.IsVVertex j x)
    (hYV : ∀ x ∈ Y, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀ j, ¬H.IsVVertex j x)
    (a b : H.carrier) (hab : HeptaOpposite (H.bag a) (H.bag b))
    (ha : ∃ x ∈ X, G.Adj x a) (hb : ∃ y ∈ Y, G.Adj y b) :
    ∀ x ∈ X, ∀ y ∈ Y, x ≠ y ∧ ¬G.Adj x y := by
  have impossible (hc : (G.induce (X ∪ Y)).Connected) : False := by
    obtain ⟨r, hr⟩ := hconf (X ∪ Y) hc (by
      intro z hz
      exact hz.elim (hXV z) (hYV z))
    obtain ⟨x, hx, hxa⟩ := ha
    obtain ⟨y, hy, hyb⟩ := hb
    exact three_consecutive_not_opposite r (H.bag a) (H.bag b)
      (hr a ⟨x, Or.inl hx, hxa⟩) (hr b ⟨y, Or.inr hy, hyb⟩) hab
  intro x hx y hy
  constructor
  · intro hxy
    exact impossible (SimpleGraph.induce_union_connected hX hY ⟨x, hx, hxy ▸ hy⟩)
  · intro hxy
    exact impossible (SimpleGraph.induce_connected_adj_union hX hY hx hy hxy)

private theorem two_step_near_opposite : ∀ t i j : Fin 7,
    (i = t - 2 ∨ i = t + 2) → (j = t - 3 ∨ j = t + 3) → HeptaNear i j := by
  decide +kernel

/-- A vertex in either two-step bag has a common neighbor with the tail's
first vertex in either opposite bag. This is the precise use of Lemma 6.6. -/
theorem IsVVertex.two_step_common_neighbor {t : Fin 7} {v : V}
    (hv : H.IsVVertex t v) (w : H.carrier)
    (hw : H.bag w = t - 2 ∨ H.bag w = t + 2) (i : Fin 7)
    (hi : i = t - 3 ∨ i = t + 3) :
    ∃ a : H.carrier, H.bag a = i ∧ G.Adj v a ∧ G.Adj w a := by
  obtain ⟨z, p, hp⟩ := hv
  by_cases hfull : ∀ a : H.carrier, (H.bag a = t - 3 ∨ H.bag a = t + 3) → G.Adj v a
  · obtain ⟨a, ha, hwa⟩ := (H.axioms.linked_of_near (H.bag w) i
      (two_step_near_opposite t (H.bag w) i hw hi)).1 w rfl
    exact ⟨a, ha, hfull a (by simpa only [ha] using hi), hwa⟩
  · have hmeet : H.MeetsBag v i := by
      rcases hi with hi | hi
      · simpa only [hi] using hp.first_minus
      · simpa only [hi] using hp.first_plus
    obtain ⟨a, ha, hva⟩ := hmeet
    exact ⟨a, ha, hva, hp.complete_near_opposites hfull w a hw (by simpa only [ha] using hi)⟩

/-- Append a central neighbor to a tail. The resulting path has odd length
and all vertices before its final core vertex come from the original tail. -/
def IsTail.extendedCentralPath {t : Fin 7} {u z : V} {p : G.Walk u z}
    (_hp : H.IsTail t p) (c : H.carrier) (hzc : G.Adj z c) : G.Walk u c.val :=
  (p.reverse.cons hzc.symm).reverse

theorem IsTail.extendedCentralPath_induced {t : Fin 7} {u z : V} {p : G.Walk u z}
    (hp : H.IsTail t p) (c : H.carrier) (hc : H.bag c = t) (hzc : G.Adj z c) :
    InducedWalk (hp.extendedCentralPath c hzc) := by
  apply InducedWalk.reverse
  apply hp.induced.reverse.cons hzc.symm
  · simpa using hp.core_not_mem_support c
  · intro k hk0 hkl
    simp only [SimpleGraph.Walk.length_reverse] at hkl
    simp only [SimpleGraph.Walk.getVert_reverse]
    exact fun hh => hp.earlier_miss_central (p.length - k) (by omega) c hc hh.symm

@[simp] theorem IsTail.extendedCentralPath_length {t : Fin 7} {u z : V} {p : G.Walk u z}
    (hp : H.IsTail t p) (c : H.carrier) (hzc : G.Adj z c) :
    (hp.extendedCentralPath c hzc).length = p.length + 1 := by
  simp [IsTail.extendedCentralPath]

theorem IsTail.extended_tailRegion_subset {t : Fin 7} {u z : V} {p : G.Walk u z}
    (hp : H.IsTail t p) (c : H.carrier) (hc : H.bag c = t) (hzc : G.Adj z c) :
    tailRegion (hp.extendedCentralPath c hzc) ⊆ {c.val} ∪ tailRegion p := by
  let Q := hp.extendedCentralPath c hzc
  have hQ := hp.extendedCentralPath_induced c hc hzc
  rintro x ⟨k, hk0, hkl, hkx⟩
  have hxu : x ≠ u := by
    intro hxu
    have hkeq : Q.getVert k = u := hkx.trans hxu
    have hh := (hQ.1.getVert_eq_start_iff hkl).mp hkeq
    omega
  have hm : x ∈ Q.support := hkx ▸ Q.getVert_mem_support k
  have hm' : x = c.val ∨ x ∈ p.support := by
    simpa only [Q, IsTail.extendedCentralPath, SimpleGraph.Walk.support_reverse,
      SimpleGraph.Walk.support_cons, List.mem_reverse, List.mem_cons] using hm
  rcases hm' with hxc | hxp
  · exact Or.inl hxc
  · obtain ⟨j, hjx, hjl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxp
    have hj0 : 0 < j := by
      by_contra hj0
      have hj : j = 0 := by omega
      subst j
      exact hxu (by simpa using hjx.symm)
    exact Or.inr ⟨j, hj0, hjl, hjx⟩

/-- Lemma n7.6. An induced path from either two-step core bag to a
nonadjacent V-vertex is even when its interior lies in a connected non-V region. -/
theorem two_step_paths_even_of_confinement (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (hconf : NoVConfinement H)
    {X : Set V} (hX : (G.induce X).Connected)
    (hXV : ∀ x ∈ X, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀ j, ¬H.IsVVertex j x)
    {t : Fin 7} {v : V} (hv : H.IsVVertex t v)
    (w : H.carrier) (hw : H.bag w = t - 2 ∨ H.bag w = t + 2)
    (hnadj : ¬G.Adj w v)
    (p : G.Walk w.val v) (hp : InducedWalk p) (hpX : InteriorIn p X) : Even p.length := by
  classical
  obtain ⟨a, ha, hva, hwa⟩ := hv.two_step_common_neighbor w hw (t - 3) (Or.inl rfl)
  have haw : a.val ≠ w.val := hwa.ne.symm
  have hav : a.val ≠ v := fun hh => hv.outside (hh ▸ a.property)
  have haX : a.val ∉ X := fun hh => (hXV a.val hh).1 a.property
  by_cases haSeen : ∃ x ∈ X, G.Adj x a
  · obtain ⟨z, q, hq⟩ := hv
    obtain ⟨c, hc, hzc⟩ := hq.last_central
    have hacO : HeptaOpposite (H.bag a) (H.bag c) := by
      rw [ha, hc]; fin_cases t <;> decide
    have hXc : ∀ x ∈ X, ¬G.Adj x c := by
      obtain ⟨r, hr⟩ := hconf X hX hXV
      intro x hx hxc
      exact three_consecutive_not_opposite r (H.bag a) (H.bag c)
        (hr a haSeen) (hr c ⟨x, hx, hxc⟩) hacO
    have hXT : ∀ x ∈ X, ∀ y ∈ tailRegion q, x ≠ y ∧ ¬G.Adj x y := by
      intro x hx y hy
      have hqpos : 0 < q.length := by obtain ⟨k, hk0, hkl, _⟩ := hy; omega
      exact H.nonV_regions_separated_of_opposite_neighbors hconf hX
        (tailRegion_connected q hqpos) hXV hq.tailRegion_nonV a c hacO haSeen
        ⟨z, ⟨q.length, hqpos, le_rfl, by simp⟩, hzc⟩ x hx y hy
    let Q := hq.extendedCentralPath c hzc
    let R := tailRegion Q
    have hQpos : 0 < Q.length := by simp [Q]
    have hR : (G.induce R).Connected := tailRegion_connected Q hQpos
    have hRsub : R ⊆ {c.val} ∪ tailRegion q := hq.extended_tailRegion_subset c hc hzc
    have hXR : ∀ x ∈ X, ∀ y ∈ R, x ≠ y ∧ ¬G.Adj x y := by
      intro x hx y hy
      rcases hRsub hy with hyc | hyq
      · have hyc' : y = c.val := hyc
        subst y
        exact ⟨fun hh => (hXV x hx).1 (hh.symm ▸ c.property), hXc x hx⟩
      · exact hXT x hx y hyq
    have hcR : c.val ∈ R := ⟨Q.length, hQpos, le_rfl, SimpleGraph.Walk.getVert_length Q⟩
    have hwc : G.Adj w c := (hq.central_complete c w hc hzc (by
      rcases hw with hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inr (Or.inr hw)))).symm
    have hvR : ∃ y ∈ R, G.Adj v y := by
      refine ⟨Q.getVert 1, ⟨1, by omega, hQpos, rfl⟩, ?_⟩
      simpa only [SimpleGraph.Walk.getVert_zero] using Q.adj_getVert_succ (i := 0) hQpos
    obtain ⟨s, hs, hsR⟩ := induced_path_through_connected R hR.preconnected ⟨c.val, hcR, hwc⟩ hvR
    have haR : a.val ∉ R := by
      intro haR
      rcases hRsub haR with hac | haq
      · have heq : H.bag a = H.bag c := congrArg H.bag (Subtype.ext hac)
        exact hacO.ne heq
      · exact (hq.tailRegion_nonV a.val haq).1 a.property
    have hma : ∀ y ∈ R, ¬G.Adj a.val y := by
      intro y hy
      rcases hRsub hy with hyc | hyq
      · have hyc' : y = c.val := hyc
        subst y
        exact H.axioms.nonadjacent_of_opposite a c hacO
      · obtain ⟨k, hk0, hkl, rfl⟩ := hyq
        exact fun hh => hq.later_miss_opposite k hk0 hkl a (Or.inl ha) hh.symm
    have hsEven : Even s.length := hG.even_of_external_common_neighbor s hs hnadj a
      (not_mem_support_of_interior_avoids s hsR haR haw hav) hwa.symm hva.symm
      (fun k hk0 hkl => hma _ (hsR k hk0 hkl))
    have hsep : SeparatedInteriors p s := by
      intro i j hi0 hil hj0 hjl
      exact hXR _ (hpX i hi0 hil) _ (hsR j hj0 hjl)
    have hwv : w.val ≠ v := fun heq => hq.first_outside (heq ▸ w.property)
    exact (hG.paths_same_parity hwv hnadj p s hp hs hsep).mpr hsEven
  · exact hG.even_of_external_common_neighbor p hp hnadj a
      (not_mem_support_of_interior_avoids p hpX haX haw hav) hwa.symm hva.symm
      (fun k hk0 hkl hka => haSeen ⟨p.getVert k, hpX k hk0 hkl, hka.symm⟩)

end HeptagramBagSystem
end TwoP3
