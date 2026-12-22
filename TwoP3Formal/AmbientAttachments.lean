import TwoP3Formal.HeptagramSystems
import TwoP3Formal.HeptagramClassification
import TwoP3Formal.Multipartite

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

/-- The complete vertex classification for an actual maximal heptagram
in the ambient graph. -/
theorem single_vertex_classification (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (v : V) (hv : v ∉ H.carrier) :
    H.IsCompleteVertex v ∨
      (∃ t, IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) t) ∨
      (∃ t, (∀ w : H.carrier, G.Adj v w → ThreeConsecutive t (H.bag w)) ∧
        ∀ a b : H.carrier, G.Adj v a → G.Adj v b → H.bag a ≠ H.bag b → G.Adj a b) := by
  exact H.axioms.single_vertex_classification (H.vertexExtension_admissible hG v hv)
    (by rintro ⟨e⟩; exact hT ⟨(H.vertexExtensionEmbedding v hv).comp e⟩)
    (fun k h => H.no_vertex_extension_of_maximal hmax v hv _ h)

theorem nonV_single_support (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (v : V) (hv : v ∉ H.carrier) (hk : ¬H.IsCompleteVertex v)
    (hV : ∀ t, ¬H.IsVVertex t v) :
    ∃ t, (∀ w : H.carrier, G.Adj v w → ThreeConsecutive t (H.bag w)) ∧
      ∀ a b : H.carrier, G.Adj v a → G.Adj v b → H.bag a ≠ H.bag b → G.Adj a b := by
  rcases H.single_vertex_classification hG hT hmax v hv with hc | ⟨t,hy⟩ | hn
  · exact False.elim (hk hc)
  · exact False.elim (hV t (H.isVVertex_of_Y v hv t hy))
  · exact hn

end HeptagramBagSystem
end TwoP3
