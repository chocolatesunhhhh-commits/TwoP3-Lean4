import TwoP3Formal.CentralBoundaryComplete
import TwoP3Formal.BoundaryDataTransport

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- Central boundary paths are even when their ends are complete to one
missing core bag. This includes the zero-length path. -/
theorem central_boundary_paths_even_of_complete_missing
    (hG : OddHoleFree G) (D : Set V) (hDW : D ⊆ H.carrierᶜ) (i f : Fin 7)
    (hfi : f ≠ i)
    (hmiss : ∀ w : H.carrier, H.bag w = f → ∀ x ∈ D, ¬G.Adj x w)
    (hcomplete : ∀ a : H.carrier, H.bag a = i → (∃ x ∈ D, G.Adj x a) →
      ∀ w : H.carrier, H.bag w = f → G.Adj a w)
    (a b : H.carrier) (ha : H.bag a = i) (hb : H.bag b = i)
    (haD : ∃ x ∈ D, G.Adj x a) (hbD : ∃ x ∈ D, G.Adj x b)
    (p : G.Walk a.val b.val) (hp : InducedWalk p) (hpD : InteriorIn p D) :
    Even p.length := by
  obtain ⟨w, hw⟩ := H.axioms.bag_surjective f
  have hwa : w.val ≠ a.val := by
    intro hh
    exact hfi (hw.symm.trans ((congrArg H.bag (Subtype.ext hh)).trans ha))
  have hwb : w.val ≠ b.val := by
    intro hh
    exact hfi (hw.symm.trans ((congrArg H.bag (Subtype.ext hh)).trans hb))
  exact hG.even_of_external_common_neighbor p hp
    (H.axioms.same_bag_nonadjacent a b (ha.trans hb.symm)) w
    (not_mem_support_of_interior_in hDW p hpD w.property hwa hwb)
    (hcomplete a ha haD w hw).symm (hcomplete b hb hbD w hw).symm
    (fun k hk0 hkl he => hmiss w hw _ (hpD k hk0 hkl) he.symm)

end HeptagramBagSystem
end TwoP3
