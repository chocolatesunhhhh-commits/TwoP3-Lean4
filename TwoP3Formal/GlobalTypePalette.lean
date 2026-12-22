import TwoP3Formal.ThreeTypeExclusion
import TwoP3Formal.PathObstructionTheorem
import TwoP3Formal.CorePalette

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

/-- The global missing type needed by the common core coloring. -/
theorem absent_type (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal) :
    ∃s : Fin 7,∀v,¬H.IsVVertex s v := by
  classical
  by_contra hn
  have hall : ∀s : Fin 7,∃v,H.IsVVertex s v := by
    intro s
    by_contra hh
    exact hn ⟨s,fun v hv => hh ⟨v,hv⟩⟩
  obtain ⟨a,ha⟩ := hall 0
  obtain ⟨b,hb⟩ := hall 1
  obtain ⟨c,hc⟩ := hall 2
  exact H.no_three_consecutive_V ha hb hc hG hT hmax
    (H.noVConfinement hG hT hmax) (H.nonVNearPathObstruction hG hT hmax)
    (H.vTypePathRestriction hG hT hmax)

/-- A single proper four-color palette matches every occurring type with
one of its two opposite bags. The palette is fixed before choosing components. -/
theorem fixed_core_palette (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal) :
    ∃s : Fin 7, (∀v,¬H.IsVVertex s v) ∧
      ∀i : Fin 7,(∃v,H.IsVVertex i v) →
        corePalette (i-s)=corePalette (i-3-s) ∨
        corePalette (i-s)=corePalette (i+3-s) := by
  obtain ⟨s,hs⟩ := H.absent_type hG hT hmax
  refine ⟨s,hs,?_⟩
  intro i ⟨v,hv⟩
  exact rotatedPalette_opposite_match s i (fun hi => hs v (hi ▸ hv))

end HeptagramBagSystem
end TwoP3
