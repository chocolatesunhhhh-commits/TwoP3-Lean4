import TwoP3Formal.OneTypePathParity
import TwoP3Formal.ComponentSupport
import TwoP3Formal.ComponentNeighborhoods

/-! The final no-crossing conclusion of manuscript Lemma n7.9. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

private theorem near_ne_two : ∀ t i : Fin 7,
    (i = t - 1 ∨ i = t + 1) → i ≠ t - 2 ∧ i ≠ t + 2 := by decide +kernel

/-- An induced path whose interior misses the two near bags has odd
length between the two second-neighbor bags. -/
theorem two_step_paths_odd_of_missing_near (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) {t : Fin 7} (u v : H.carrier)
    (hu : H.bag u = t - 2) (hv : H.bag v = t + 2)
    (p : G.Walk u.val v.val) (hp : InducedWalk p)
    (hout : ∀ k, 0 < k → k < p.length → p.getVert k ∉ H.carrier)
    (hmiss : ∀ k, 0 < k → k < p.length → ∀ w : H.carrier,
      (H.bag w = t - 1 ∨ H.bag w = t + 1) → ¬G.Adj (p.getVert k) w) :
    Odd p.length := by
  obtain ⟨a, b, ha, hb, hua, hab, hbv⟩ := H.axioms.three_edge_path t u v hu hv
  have hno (w : H.carrier) (hw : H.bag w = t - 1 ∨ H.bag w = t + 1) :
      w.val ∉ p.support := by
    apply not_mem_support_of_interior_avoids p (R := H.carrierᶜ) hout
      (fun hh => hh w.property)
    · intro hh
      have hh' : H.bag w = H.bag u := congrArg H.bag (Subtype.ext hh)
      rw [hu] at hh'
      exact (near_ne_two t (H.bag w) hw).1 hh'
    · intro hh
      have hh' : H.bag w = H.bag v := congrArg H.bag (Subtype.ext hh)
      rw [hv] at hh'
      exact (near_ne_two t (H.bag w) hw).2 hh'
  exact hG.odd_of_external_three_edge_closure p hp a b
    (hno a (Or.inl ha)) (hno b (Or.inr hb)) hua hab hbv
    (H.axioms.nonadjacent_of_opposite u b (by rw [hu, hb]; fin_cases t <;> decide))
    (H.axioms.nonadjacent_of_opposite a v (by rw [ha, hv]; fin_cases t <;> decide))
    (fun k hk0 hkl hadj => hmiss k hk0 hkl a (Or.inl ha) hadj.symm)
    (fun k hk0 hkl hadj => hmiss k hk0 hkl b (Or.inr hb) hadj.symm)

/-- A connected one-type region cannot contact both second-neighbor bags. -/
theorem one_type_region_no_two_step_contacts
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀ x ∈ D, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x)
    {t : Fin 7} (hex : H.OccursIn D t)
    (htypes : ∀ x ∈ D, ∀ s, H.IsVVertex s x → s = t)
    (u v : H.carrier) (hu : H.bag u = t - 2) (hv : H.bag v = t + 2)
    (huD : ∃ x ∈ D, G.Adj x u) (hvD : ∃ x ∈ D, G.Adj x v) : False := by
  obtain ⟨p, hp, hpD⟩ := induced_path_through_connected D hD
    (by obtain ⟨x,hx,hxu⟩ := huD; exact ⟨x,hx,hxu.symm⟩)
    (by obtain ⟨x,hx,hxv⟩ := hvD; exact ⟨x,hx,hxv.symm⟩)
  have he := H.one_type_two_step_paths_even hG hT hmax u v hu hv p hp (by
    intro k hk0 hkl
    exact ⟨(hout _ (hpD k hk0 hkl)).1, (hout _ (hpD k hk0 hkl)).2,
      htypes _ (hpD k hk0 hkl)⟩)
  have ho := H.two_step_paths_odd_of_missing_near hG.2 u v hu hv p hp
    (fun k hk0 hkl => (hout _ (hpD k hk0 hkl)).1) (by
      intro k hk0 hkl w hw
      exact H.one_type_region_misses_near hG hT hmax D hD hout hex htypes
        w hw _ (hpD k hk0 hkl))
  exact (Nat.not_even_iff_odd.mpr ho) he

/-- Manuscript n7.9 in the four-bag form used by the boundary-coloring
argument. All component and path facts are proved from the graph hypotheses. -/
theorem one_type_region_four_bag_support
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀ x ∈ D, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x)
    {t : Fin 7} (hex : H.OccursIn D t)
    (htypes : ∀ x ∈ D, ∀ s, H.IsVVertex s x → s = t) :
    ∃ r : Fin 7, (r = t - 2 ∨ r = t + 2) ∧ ∀ w : H.carrier,
      (∃ x ∈ D, G.Adj x w) → TailFourBagSupport t r (H.bag w) := by
  classical
  by_cases hm : ∃ u : H.carrier, H.bag u = t - 2 ∧ ∃ x ∈ D, G.Adj x u
  · obtain ⟨u, hu, huD⟩ := hm
    refine ⟨t - 2, Or.inl rfl, ?_⟩
    intro w hwD
    rcases H.one_type_region_support hG hT hmax D hD hout hex htypes w hwD with
      hw | hw | hw | hw | hw
    · exact Or.inl hw
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (Or.inl hw))
    · exact Or.inr (Or.inr (Or.inr hw))
    · exact False.elim (H.one_type_region_no_two_step_contacts hG hT hmax D hD hout
        hex htypes u w hu hw huD hwD)
  · refine ⟨t + 2, Or.inr rfl, ?_⟩
    intro w hwD
    rcases H.one_type_region_support hG hT hmax D hD hout hex htypes w hwD with
      hw | hw | hw | hw | hw
    · exact Or.inl hw
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (Or.inl hw))
    · exact False.elim (hm ⟨w, hw, hwD⟩)
    · exact Or.inr (Or.inr (Or.inr hw))

end HeptagramBagSystem
end TwoP3
