import TwoP3Formal.AdjacentTypePaths

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- Claim n7.4.1: a non-V region attached to type t cannot see bag t+2
when the next type is present. -/
theorem no_nonV_region_forward_extra {t : Fin 7} {u v : V}
    (hu : H.IsVVertex t u) (hv : H.IsVVertex (t+1) v)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction)
    {X : Set V} (hX : (G.induce X).Connected)
    (hXV : ∀x∈X,x∉H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀j,¬H.IsVVertex j x)
    (huX : ∃x∈X,G.Adj u x) (w : H.carrier) (hw : H.bag w=t+2)
    (hwX : ∃x∈X,G.Adj x w) : False := by
  obtain ⟨s,p,hp⟩ := hu
  obtain ⟨z,q,hq⟩ := hv
  have hu : H.IsVVertex t u := ⟨s,p,hp⟩
  have huv := hp.consecutive_adjacent hq hG.2 hconf hblock
  have huw := hp.misses_forward_extra hq hG hT hmax huv w hw
  obtain ⟨P,hP,hPX⟩ := induced_path_through_connected X hX.preconnected
    (by obtain ⟨x,hx,hxw⟩ := hwX; exact ⟨x,hx,hxw.symm⟩) huX
  have hPeven := H.two_step_paths_even_of_confinement hG.2 hconf hX hXV hu
    w (Or.inr hw) (fun hh => huw hh.symm) P hP hPX
  have hPXrev : InteriorIn P.reverse X := by
    intro k hk0 hkl
    simp only [SimpleGraph.Walk.length_reverse] at hkl
    rw [SimpleGraph.Walk.getVert_reverse]
    exact hPX _ (by omega) (by omega)
  obtain ⟨b,hb,hzb⟩ := hq.last_central
  obtain ⟨R,hR,hRodd,hRs⟩ := hp.consecutive_extra_path hq hblock huv w hw huw b hb hzb
  have hXq := hq.separated_of_near_neighbor hblock hX hXV w
    (Or.inr (by rw [hw]; ring)) hwX
  have hXb : ∀x∈X,¬G.Adj x b := by
    intro x hx
    exact H.nonV_region_misses_near hblock hX hXV hu huX x hx b (Or.inr hb)
  have hsep : SeparatedInteriors P.reverse R := by
    intro i j hi0 hil hj0 hjl
    have hxX := hPXrev i hi0 hil
    have hyu : R.getVert j≠u := by
      intro hh
      have he := hR.1.getVert_injOn hjl.le (Nat.zero_le _)
        (show R.getVert j=R.getVert 0 by simpa using hh)
      omega
    have hyw : R.getVert j≠w.val := by
      intro hh
      have he := hR.1.getVert_injOn hjl.le (le_refl R.length)
        (show R.getVert j=R.getVert R.length by simpa using hh)
      omega
    rcases hRs _ (R.getVert_mem_support j) with hh | hh | hh | hh
    · exact (hyu hh).elim
    · exact hXq _ hxX _ hh
    · refine ⟨?_,?_⟩
      · intro he
        exact (hXV _ hxX).1 ((he.trans hh) ▸ b.property)
      · intro he
        exact hXb _ hxX (hh ▸ he)
    · exact (hyw hh).elim
  have hune : u≠w.val := fun hh => hp.first_outside (hh ▸ w.property)
  have hevenR := (hG.2.paths_same_parity hune huw P.reverse R hP.reverse hR hsep).mp
    (by simpa using hPeven)
  exact (Nat.not_even_iff_odd.mpr hRodd) hevenR

end HeptagramBagSystem
end TwoP3
