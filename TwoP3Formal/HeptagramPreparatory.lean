import TwoP3Formal.NoTail
import TwoP3Formal.UniqueTail
import TwoP3Formal.NoVBoundary

/-! The actual no-V component branch, with confinement proved from the
manuscript's forbidden-subgraph hypotheses rather than assumed. -/
namespace TwoP3
open SimpleGraph
namespace HeptagramBagSystem
variable {V : Type*} {G : SimpleGraph V}

theorem tail_type_unique (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {t j : Fin 7} {u v w : V} {p : G.Walk u v} {q : G.Walk u w}
    (hp : H.IsTail t p) (hq : H.IsTail j q) : t=j :=
  H.unique_tail_type hG.2 (H.noVConfinement hG hT hmax) hp hq

noncomputable def compliantSeparation_of_noV_component
    (F : FinGraph) (H : HeptagramBagSystem F.graph)
    (hG : Admissible F.graph) (hT : ¬Nonempty (T11 ↪g F.graph))
    (hmax : H.IsMaximal)
    (c : OutsideComponent F.graph (H.carrier ∪ {v | H.IsCompleteVertex v}))
    (hnV : ∀ x ∈ outsidePart F.graph (H.carrier ∪ {v | H.IsCompleteVertex v}) c,
      ∀ t, ¬H.IsVVertex t x) : CompliantSeparation F := by
  let K := {v | H.IsCompleteVertex v}
  let D := outsidePart F.graph (H.carrier ∪ K) c
  have hc := outsidePart_closedConnectedRegion (H.carrier ∪ K) c
  have hout : ∀x ∈ D, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧
      ∀t,¬H.IsVVertex t x := by
    intro x hx
    have hnot := outsidePart_not_mem_core hx
    exact ⟨fun hh => hnot (Or.inl hh), fun hh => hnot (Or.inr hh), hnV x hx⟩
  let conf := H.noVConfinement hG hT hmax D hc.connected hout
  let t := Classical.choose conf
  have ht := Classical.choose_spec conf
  exact H.axioms.compliantSeparation_of_confined_component_admissible F hG
    (fun x hx => (hout x hx).1) hc.connected
    (outsidePart_neighbors_subset_core _ c)
    (fun k hk w hw => hk ⟨w,hw⟩) t
    (fun w ⟨x,hx,hwx⟩ => ht w ⟨x,hx,hwx.symm⟩)

end HeptagramBagSystem
end TwoP3
