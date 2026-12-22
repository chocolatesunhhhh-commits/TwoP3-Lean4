import TwoP3Formal.Tails
import TwoP3Formal.HeptagramAttachments

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- The precise conclusion of the connected-set lemma, kept as a named
proposition so its uses and its eventual proof can be audited separately.
This declaration is a definition, not an axiom. -/
def NoVConfinement (H : HeptagramBagSystem G) : Prop :=
  ∀ X : Set V, (G.induce X).Connected →
    (∀ x ∈ X, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧
      ∀ t, ¬H.IsVVertex t x) →
    ∃ r : Fin 7, ∀ w : H.carrier,
      (∃ x ∈ X, G.Adj x w) → ThreeConsecutive r (H.bag w)

end TwoP3
