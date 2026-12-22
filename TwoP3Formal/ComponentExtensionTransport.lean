import TwoP3Formal.ComponentNormalization
import TwoP3Formal.HeptagramComponentGluing

/-! Applying a normalized local extension without changing the global coloring. -/
namespace TwoP3
open SimpleGraph
namespace HeptagramBagSystem
variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- The local boundary extension target, stated on the actual induced graph. -/
def CoreBoundaryExtends (H : HeptagramBagSystem G) {q : ℕ}
    (g : H.FixedCoreColoring q) (c : OutsideComponent G H.coloringCore) : Prop :=
  ∃ f : (G.induce (componentClosedSet G H.coloringCore c)).Coloring (Fin q),
    ∀v (hv : v∈externalNeighborhood G (outsidePart G H.coloringCore c)),
      f ⟨v,Or.inr hv⟩ = g.coloring ⟨v,outsidePart_neighbors_subset_core _ c hv⟩

theorem component_extension_of_normalized (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {q : ℕ} (g : H.FixedCoreColoring q) (c : OutsideComponent G H.coloringCore)
    (hV : ∃t,H.OccursIn (outsidePart G H.coloringCore c) t)
    (hc : (G.induce (componentClosedSet G H.coloringCore c)).Colorable q)
    (hn : ∀ (H' : HeptagramBagSystem G), H'.IsMaximal →
      ∀ (g' : H'.FixedCoreColoring q) (c' : OutsideComponent G H'.coloringCore),
      H'.NormalizedComponentShape (outsidePart G H'.coloringCore c') →
      (G.induce (componentClosedSet G H'.coloringCore c')).Colorable q →
      H'.CoreBoundaryExtends g' c') : H.CoreBoundaryExtends g c := by
  have hD := outsidePart_closedConnectedRegion H.coloringCore c
  have hVV : ∃v∈outsidePart G H.coloringCore c,∃t,H.IsVVertex t v := by
    obtain ⟨t,v,hv,ht⟩ := hV
    exact ⟨v,hv,t,ht⟩
  rcases H.normalize_component hG hT hmax hD hVV with ⟨r,hr⟩ | ⟨r,hr⟩
  · exact hn (H.rotate r) hmax (g.rotate r) c hr hc
  · exact hn (H.reflect.rotate r) hmax (g.reflect.rotate r) c hr hc

end HeptagramBagSystem
end TwoP3
