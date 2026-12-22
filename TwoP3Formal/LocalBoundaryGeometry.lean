import TwoP3Formal.LocalBoundaryParts
import TwoP3Formal.ComponentCentralPaths
import TwoP3Formal.OneTypeNoCrossing

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

/-- The already established graph properties used by the local boundary
coloring argument. The constructor below obtains them from the normalized
component shape and the original graph hypotheses. -/
structure LocalBoundaryGeometry (H : HeptagramBagSystem G) (D : Set V) (two : Bool) : Prop where
  occurs : ∀ t, LocalActiveType two t ↔ H.OccursIn D t
  support : ∀ w : H.carrier, (∃ x ∈ D, G.Adj x w) →
    NormalizedBoundarySupport two (H.bag w)
  central : ∀ t, LocalActiveType two t →
    ∃ z : H.carrier, H.bag z = t ∧ ∃ x ∈ D, G.Adj x z
  opposite_complete : ∀ t, LocalActiveType two t → ∀ v ∈ D, H.IsVVertex t v →
    ∀ w : H.carrier, (H.bag w = t - 3 ∨ H.bag w = t + 3) →
      (∃ x ∈ D, G.Adj x w) → G.Adj v w
  central_complete : ∀ t, LocalActiveType two t → ∀ z : H.carrier,
    H.bag z = t → (∃ x ∈ D, G.Adj x z) → ∀ w : H.carrier,
      (H.bag w = t - 2 ∨ H.bag w = t - 1 ∨ H.bag w = t + 1 ∨ H.bag w = t + 2) →
      G.Adj z w
  hits : ∀ t, LocalActiveType two t → H.OppositeBoundaryPathHits D t
  small_complete : ∀ i j : Fin 3, i ≠ j → ∀ {u v},
    u ∈ boundaryCorePart (G := G) H.bag D (localSmallIndex i) →
    v ∈ boundaryCorePart (G := G) H.bag D (localSmallIndex j) → G.Adj u v

end HeptagramBagSystem
end TwoP3
