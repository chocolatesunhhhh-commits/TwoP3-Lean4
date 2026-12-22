import TwoP3Formal.FixedCoreColoring
import TwoP3Formal.HarmoniousMatching

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem.FixedCoreColoring
variable {H : HeptagramBagSystem G} {q : ℕ}

/-- Every stable subset of the complete-to-core vertices receives a
single color in the fixed global coloring. -/
theorem equal_on_nonadjacent_complete (c : FixedCoreColoring H q)
    {u v : V} (hu : H.IsCompleteVertex u) (hv : H.IsCompleteVertex v)
    (huv : ¬G.Adj u v) :
    c.coloring ⟨u, Or.inr hu⟩ = c.coloring ⟨v, Or.inr hv⟩ := by
  rw [c.on_complete ⟨u,hu⟩, c.on_complete ⟨v,hv⟩]
  congr 1
  apply Classical.byContradiction
  intro hn
  exact huv ((c.parts.adj_iff (u := ⟨u,hu⟩) (v := ⟨v,hv⟩)).mpr hn)

end HeptagramBagSystem.FixedCoreColoring
end TwoP3
