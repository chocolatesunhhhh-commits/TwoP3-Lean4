import TwoP3Formal.FixedCoreColoring
import TwoP3Formal.HeptagramPreparatory
import TwoP3Formal.ComponentNonneighbor

/-! Final component gluing with the actual core, palette, and separation. -/
namespace TwoP3
open SimpleGraph
namespace HeptagramBagSystem

/-- Once the local boundary extension is proved, all other hypotheses of the
compliant-cutset construction follow from the graph hypotheses. -/
noncomputable def compliantSeparation_of_fixedCore_extensions
    (F : FinGraph) (H : HeptagramBagSystem F.graph)
    (hG : Admissible F.graph) (hT : ¬Nonempty (T11 ↪g F.graph))
    (hmax : H.IsMaximal) (d : OutsideComponent F.graph H.coloringCore)
    (hex : ∀ (q : ℕ) (g : H.FixedCoreColoring q)
      (c : OutsideComponent F.graph H.coloringCore),
      (∃t, H.OccursIn (outsidePart F.graph H.coloringCore c) t) →
      (F.graph.induce (componentClosedSet F.graph H.coloringCore c)).Colorable q →
      ∃ f : (F.graph.induce (componentClosedSet F.graph H.coloringCore c)).Coloring (Fin q),
        ∀ v (hv : v ∈ externalNeighborhood F.graph (outsidePart F.graph H.coloringCore c)),
          f ⟨v, Or.inr hv⟩ = g.coloring ⟨v, outsidePart_neighbors_subset_core _ c hv⟩) :
    CompliantSeparation F := by
  classical
  by_cases hnV : ∃ c : OutsideComponent F.graph H.coloringCore,
      ∀x∈outsidePart F.graph H.coloringCore c, ∀t, ¬H.IsVVertex t x
  · let c := Classical.choose hnV
    exact H.compliantSeparation_of_noV_component F hG hT hmax c (Classical.choose_spec hnV)
  · let q := componentPaletteSize F.graph H.coloringCore d
    let g := H.fixedCoreColoring_for_component hG hT hmax d
    apply TwoP3.compliantSeparation_of_component_extensions F H.coloringCore d g.coloring
      (H.component_has_core_nonneighbor hG hT hmax d)
    intro c hc
    apply hex q g c ?_ hc
    by_contra hn
    apply hnV
    refine ⟨c,?_⟩
    intro x hx t ht
    exact hn ⟨t,x,hx,ht⟩

end HeptagramBagSystem
end TwoP3
