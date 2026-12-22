import TwoP3Formal.PathObstructionWalks
import TwoP3Formal.VPathParity

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

/-- Explicit interface for the complete Appendix A.3 conclusion. -/
def SpecifiedTailPathObstruction (H : HeptagramBagSystem G) : Prop :=
  ∀{t : Fin 7}{u v : V}{p : G.Walk u v},H.PathObstructionData t p → False

/-- Consecutive recorded V-types along a path differ by at most one. -/
def VTypePathRestriction (H : HeptagramBagSystem G) : Prop :=
  ∀{t j : Fin 7}{u v : V}(p : G.Walk u v),InducedWalk p →
    H.IsVVertex t u → H.IsVVertex j v →
    (∀k,0<k → k<p.length → H.ObstructionInternal (p.getVert k)) →
    j=t ∨ j=t-1 ∨ j=t+1

theorem SpecifiedTailPathObstruction.nonV {H : HeptagramBagSystem G}
    (h : H.SpecifiedTailPathObstruction) : H.NonVNearPathObstruction := by
  intro u v t p hp hu hv hw
  have hp0 : 0<p.length := by
    by_contra hn
    have he := p.eq_of_length_eq_zero (by omega)
    obtain ⟨z,q,hq⟩ := hu
    rcases hw with ⟨a,ha,hva⟩ | ⟨a,ha,hva⟩
    · exact hq.miss_near 0 (Nat.zero_le _) a (Or.inl ha) (by simpa [he] using hva)
    · exact hq.miss_near 0 (Nat.zero_le _) a (Or.inr ha) (by simpa [he] using hva)
  have hv' : H.ObstructionInternal v := by simpa using hv p.length hp0 le_rfl
  apply h
  refine ⟨hp,hu,fun k hk0 hkl => hv k hk0 hkl.le,hv'.1,hv'.2.1,hw,?_,?_⟩
  · intro hy
    exact hv'.2.2 (t-1) (H.isVVertex_of_Y v hv'.1 (t-1) hy)
  · intro hy
    exact hv'.2.2 (t+1) (H.isVVertex_of_Y v hv'.1 (t+1) hy)

theorem SpecifiedTailPathObstruction.types {H : HeptagramBagSystem G}
    (h : H.SpecifiedTailPathObstruction) : H.VTypePathRestriction := by
  intro t j u v p hp hu hv hint
  by_contra hn
  obtain ⟨z,q,hq⟩ := hv
  have hindices : (j-3=t-1 ∨ j-3=t+1) ∨ (j+3=t-1 ∨ j+3=t+1) := by
    have hh : ∀t j : Fin 7, ¬(j=t ∨ j=t-1 ∨ j=t+1) →
      (j-3=t-1 ∨ j-3=t+1) ∨ (j+3=t-1 ∨ j+3=t+1) := by decide
    exact hh t j hn
  have hnear : H.MeetsBag v (t-1) ∨ H.MeetsBag v (t+1) := by
    rcases hindices with (hh | hh) | (hh | hh)
    · exact Or.inl (hh ▸ hq.first_minus)
    · exact Or.inr (hh ▸ hq.first_minus)
    · exact Or.inl (hh ▸ hq.first_plus)
    · exact Or.inr (hh ▸ hq.first_plus)
  apply h
  refine ⟨hp,hu,hint,hq.first_outside,hq.first_not_complete,hnear,?_,?_⟩
  · intro hy
    exact hn (Or.inr (Or.inl (H.tail_type_of_Y (t-1) j hy hq)))
  · intro hy
    exact hn (Or.inr (Or.inr (H.tail_type_of_Y (t+1) j hy hq)))

end HeptagramBagSystem
end TwoP3
