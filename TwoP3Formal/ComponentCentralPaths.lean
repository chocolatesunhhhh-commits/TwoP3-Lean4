import TwoP3Formal.ComponentSupport
import TwoP3Formal.ComponentOppositeParity

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- Both assertions for central-to-opposite paths in n7.4, with all
component typing and support hypotheses proved from the graph assumptions. -/
theorem component_central_opposite_paths
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x)
    {t : Fin 7} (ht : H.OccursIn D t)
    (a b : H.carrier) (ha : H.bag a=t)
    (hb : H.bag b=t-3 ∨ H.bag b=t+3)
    (p : G.Walk a.val b.val) (hp : InducedWalk p) (hpD : InteriorIn p D) :
    Even p.length ∧ ∃k,0<k ∧ k<p.length ∧ H.IsVVertex t (p.getVert k) := by
  have hconf : NoVConfinement H := H.noVConfinement hG hT hmax
  have hblock : H.NonVNearPathObstruction := H.nonVNearPathObstruction hG hT hmax
  have hDW : D⊆H.carrierᶜ := fun x hx => (hout x hx).1
  rcases H.component_type_cases hG hT hmax D hD hout ⟨t,ht⟩ with
    ⟨s,hs,htypes⟩ | ⟨s,hs,hs1,htypes⟩
  · have hts : t=s := by
      obtain ⟨v,hvD,hv⟩ := ht
      exact htypes v hvD t hv
    subst s
    have hhit := central_opposite_path_meets_type hconf hblock D t hout
      (fun x hx j hj => Or.inl (htypes x hx j hj)) a b ha hb p hp hpD
    refine ⟨?_,hhit⟩
    rcases hb with hb | hb
    · exact central_opposite_path_even_of_missing hG.2 D hDW t a b ha (Or.inl hb)
        (t-1) (Or.inr (Or.inr (Or.inl ⟨hb,rfl⟩)))
        (fun x hx w hw => one_type_region_misses_near hG hT hmax D hD hout hs
          htypes w (Or.inl hw) x hx) p hp hpD
    · exact central_opposite_path_even_of_missing hG.2 D hDW t a b ha (Or.inr hb)
        (t+1) (Or.inr (Or.inr (Or.inr ⟨hb,rfl⟩)))
        (fun x hx w hw => one_type_region_misses_near hG hT hmax D hD hout hs
          htypes w (Or.inr hw) x hx) p hp hpD
  · have hts : t=s ∨ t=s+1 := by
      obtain ⟨v,hvD,hv⟩ := ht
      exact htypes v hvD t hv
    rcases hts with hts | hts
    · subst s
      have hhit := central_opposite_path_meets_type hconf hblock D t hout
        (fun x hx j hj => (htypes x hx j hj).elim Or.inl (fun he => Or.inr (Or.inr he)))
        a b ha hb p hp hpD
      refine ⟨?_,hhit⟩
      exact central_opposite_path_even_of_missing hG.2 D hDW t a b ha hb
        (t+2) (Or.inr (Or.inl rfl))
        (fun x hx w hw => two_type_region_misses_outer hG hT hmax D hD hout hs hs1
          htypes w (Or.inr hw) x hx) p hp hpD
    · rw [hts] at ha hb ⊢
      have hhit := central_opposite_path_meets_type hconf hblock D (s+1) hout
        (fun x hx j hj => (htypes x hx j hj).elim
          (fun he => Or.inr (Or.inl (by rw [he]; ring))) Or.inl)
        a b ha hb p hp hpD
      refine ⟨?_,hhit⟩
      exact central_opposite_path_even_of_missing hG.2 D hDW (s+1) a b ha hb
        (s-1) (Or.inl (by ring))
        (fun x hx w hw => two_type_region_misses_outer hG hT hmax D hD hout hs hs1
          htypes w (Or.inl hw) x hx) p hp hpD

end HeptagramBagSystem
end TwoP3
