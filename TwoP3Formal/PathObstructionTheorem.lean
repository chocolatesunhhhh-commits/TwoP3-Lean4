import TwoP3Formal.PathObstructionTypeSix
import TwoP3Formal.TypePathRestriction

/-! The specified-tail path obstruction, with all cases proved. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
namespace PathObstructionData
variable {H : HeptagramBagSystem G}

private theorem normalized_false {u v : V} {p : G.Walk u v}
    (hp : H.PathObstructionData 0 p) (hmin : hp.IsMinimal)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hv1 : H.MeetsBag v 1) : False := by
  obtain ⟨s,hs,hr,⟨a,S,hS,hSsub⟩,b,T,hTt,hTsub⟩ :=
    hp.two_contained_tails hmin hG hT hmax hv1
  rcases hs with rfl | rfl
  · exact hp.not_last_type_four hr hmin hG hT hmax hv1 S hS hSsub T hTt hTsub
  · exact hp.not_last_type_five hr hmin hG hT hmax hv1 S T hS hTt hSsub hTsub

/-- Corrected Lemma 5.9 / manuscript label 6.5. The endpoint may be a
V-vertex; only the two specified neighboring Y-types are excluded. -/
theorem false {t : Fin 7} {u v : V} {p : G.Walk u v}
    (hp : H.PathObstructionData t p)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal) : False := by
  obtain ⟨s,a,b,q,hq,hmin⟩ := hp.exists_minimal
  have hq0 : (H.rotate s).PathObstructionData 0 q := by simpa using hq.rotate s
  have hm0 : hq0.IsMinimal := hmin.rotate s
  rcases hq0.last_near with hn | hn
  · have hqr : (H.rotate s).reflect.PathObstructionData 0 q := by simpa using hq0.reflect
    have hmr : hqr.IsMinimal := hm0.reflect
    have hn1 : (H.rotate s).reflect.MeetsBag b 1 :=
      ((H.rotate s).meetsBag_reflect_iff (0-1) b).mpr hn
    exact hqr.normalized_false hmr hG hT hmax hn1
  · exact hq0.normalized_false hm0 hG hT hmax hn

end PathObstructionData

theorem specifiedTailPathObstruction (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal) :
    H.SpecifiedTailPathObstruction := by
  intro t u v p hp
  exact hp.false hG hT hmax

theorem nonVNearPathObstruction (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal) :
    H.NonVNearPathObstruction :=
  SpecifiedTailPathObstruction.nonV (H.specifiedTailPathObstruction hG hT hmax)

theorem vTypePathRestriction (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal) :
    H.VTypePathRestriction :=
  SpecifiedTailPathObstruction.types (H.specifiedTailPathObstruction hG hT hmax)

end HeptagramBagSystem
end TwoP3
