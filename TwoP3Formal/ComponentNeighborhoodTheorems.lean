import TwoP3Formal.OneTypeNoCrossing
import TwoP3Formal.ComponentTypeNeighborhoods
import TwoP3Formal.ComponentCentralPaths
import TwoP3Formal.CentralBoundaryComplete

/-! The full n7.7 and n7.8 neighborhood statements, with all preceding
component-shape hypotheses discharged. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

theorem component_V_complete_opposite_boundary
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀ x ∈ D, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x)
    {t : Fin 7} {v : V} (hvD : v ∈ D) (hv : H.IsVVertex t v)
    (w : H.carrier) (hw : H.bag w = t - 3 ∨ H.bag w = t + 3)
    (hwD : ∃ x ∈ D, G.Adj x w) : G.Adj v w := by
  have hex : H.OccursIn D t := ⟨v, hvD, hv⟩
  apply H.V_complete_opposite_boundary hG hT hmax (H.nonVNearPathObstruction hG hT hmax)
    D hD (fun x hx => (hout x hx).1) t ?_ hv hvD w hw hwD
  rcases H.component_type_cases hG hT hmax D hD hout ⟨t, hex⟩ with
    ⟨s, hs, htypes⟩ | ⟨s, hs, hs1, htypes⟩
  · have hts : t = s := htypes v hvD t hv
    subst s
    exact Or.inr (H.one_type_region_four_bag_support hG hT hmax D hD hout hs htypes)
  · rcases htypes v hvD t hv with hts | hts
    · subst s
      obtain ⟨u, huD, hu⟩ := hs1
      exact Or.inl ⟨u, huD, Or.inl hu⟩
    · obtain ⟨u, huD, hu⟩ := hs
      exact Or.inl ⟨u, huD, Or.inr (by simpa only [hts, add_sub_cancel_right] using hu)⟩

theorem component_V_opposite_neighborhood_eq
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀ x ∈ D, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x)
    {t : Fin 7} {u v : V} (huD : u ∈ D) (hvD : v ∈ D)
    (hu : H.IsVVertex t u) (hv : H.IsVVertex t v)
    (w : H.carrier) (hw : H.bag w = t - 3 ∨ H.bag w = t + 3) :
    G.Adj u w ↔ G.Adj v w := by
  exact H.V_opposite_neighborhood_eq D t
    (fun v hvD hv => H.component_V_complete_opposite_boundary hG hT hmax D hD hout hvD hv)
    huD hvD hu hv w hw

theorem component_one_type_side_boundary_complete
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀ x ∈ D, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x)
    {t : Fin 7} (hex : H.OccursIn D t)
    (htypes : ∀ v ∈ D, ∀ j, H.IsVVertex j v → j = t)
    (w n : H.carrier) (hw : H.bag w = t - 2 ∨ H.bag w = t + 2)
    (hn : H.bag n = t - 3 ∨ H.bag n = t + 3)
    (hwD : ∃ x ∈ D, G.Adj x w) (hnD : ∃ x ∈ D, G.Adj x n) : G.Adj w n := by
  exact H.one_type_side_boundary_complete hG hT hmax (H.nonVNearPathObstruction hG hT hmax)
    D hD hout t hex htypes
    (fun v hvD hv => H.component_V_complete_opposite_boundary hG hT hmax D hD hout hvD hv)
    w n hw hn hwD hnD

/-- The central boundary completeness claim without any separate component
classification or path-meeting premise. -/
theorem component_central_boundary_complete
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀ x ∈ D, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x)
    {t : Fin 7} (hex : H.OccursIn D t)
    (a : H.carrier) (ha : H.bag a = t) (haD : ∃ x ∈ D, G.Adj x a) :
    ∀ b : H.carrier, (H.bag b = t - 2 ∨ H.bag b = t - 1 ∨
      H.bag b = t + 1 ∨ H.bag b = t + 2) → G.Adj a b := by
  have hnear : ∀ v ∈ D, ∀ j, H.IsVVertex j v → j = t ∨ j = t + 1 ∨ j = t - 1 := by
    obtain ⟨u, huD, hu⟩ := hex
    rcases H.component_type_cases hG hT hmax D hD hout ⟨t, u, huD, hu⟩ with
      ⟨s, _, htypes⟩ | ⟨s, _, _, htypes⟩
    · have hts : t = s := htypes u huD t hu
      exact fun v hv j hvj => Or.inl ((htypes v hv j hvj).trans hts.symm)
    · rcases htypes u huD t hu with hts | hts
      · subst s
        exact fun v hv j hvj => (htypes v hv j hvj).elim Or.inl (fun he => Or.inr (Or.inl he))
      · intro v hv j hvj
        rcases htypes v hv j hvj with hjs | hjs
        · exact Or.inr (Or.inr (by rw [hts, hjs, add_sub_cancel_right]))
        · exact Or.inl (hjs.trans hts.symm)
  exact H.central_boundary_complete hG hT hmax D hD hout t hex hnear
    (fun j v hvD hv => H.component_V_complete_opposite_boundary hG hT hmax D hD hout hvD hv)
    (fun a b ha _ hb _ p hp hpD =>
      (H.component_central_opposite_paths hG hT hmax D hD hout hex a b ha hb p hp hpD).2)
    a ha haD

end HeptagramBagSystem
end TwoP3
