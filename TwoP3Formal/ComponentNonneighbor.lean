import TwoP3Formal.ComponentSupport

namespace TwoP3
open SimpleGraph
namespace HeptagramBagSystem
variable {V : Type*} {G : SimpleGraph V}

theorem component_has_missing_bag (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (c : OutsideComponent G (H.carrier ∪ {v | H.IsCompleteVertex v})) :
    ∃r : Fin 7, ∀w : H.carrier, H.bag w=r →
      ∀x∈outsidePart G (H.carrier ∪ {v | H.IsCompleteVertex v}) c, ¬G.Adj x w := by
  classical
  let D := outsidePart G (H.carrier ∪ {v | H.IsCompleteVertex v}) c
  have hD := outsidePart_closedConnectedRegion (H.carrier ∪ {v | H.IsCompleteVertex v}) c
  have hout : ∀x∈D, x∉H.carrier ∧ ¬H.IsCompleteVertex x := by
    intro x hx
    exact ⟨fun hh => hD.outside hx (Or.inl hh), fun hh => hD.outside hx (Or.inr hh)⟩
  by_cases hV : ∃t, H.OccursIn D t
  · rcases H.component_type_cases hG hT hmax D hD.connected.preconnected hout hV with h | h
    · obtain ⟨t,ht,htypes⟩ := h
      exact ⟨t-1,fun w hw => H.one_type_region_misses_near hG hT hmax D
        hD.connected.preconnected hout ht htypes w (Or.inl hw)⟩
    · obtain ⟨t,ht,ht1,htypes⟩ := h
      exact ⟨t-1,fun w hw => H.two_type_region_misses_outer hG hT hmax D
        hD.connected.preconnected hout ht ht1 htypes w (Or.inl hw)⟩
  · obtain ⟨r,hr⟩ := H.noVConfinement hG hT hmax D hD.connected
      (fun x hx => ⟨(hout x hx).1,(hout x hx).2,fun t ht => hV ⟨t,x,hx,ht⟩⟩)
    refine ⟨r+3,?_⟩
    intro w hw x hx hxw
    have hh := hr w ⟨x,hx,hxw⟩
    rw [hw] at hh
    exact (show ∀r : Fin 7, ¬ThreeConsecutive r (r+3) from by decide) r hh

theorem component_has_core_nonneighbor (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (c : OutsideComponent G (H.carrier ∪ {v | H.IsCompleteVertex v})) :
    ∃w∈H.carrier ∪ {v | H.IsCompleteVertex v},
      w∉externalNeighborhood G (outsidePart G (H.carrier ∪ {v | H.IsCompleteVertex v}) c) := by
  obtain ⟨r,hr⟩ := H.component_has_missing_bag hG hT hmax c
  obtain ⟨w,hw⟩ := H.axioms.bag_surjective r
  refine ⟨w,Or.inl w.property,?_⟩
  rintro ⟨_,x,hx,hwx⟩
  exact hr w hw x hx hwx.symm

end HeptagramBagSystem
end TwoP3
