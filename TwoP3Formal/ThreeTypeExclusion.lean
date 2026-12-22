import TwoP3Formal.TypeTailSeparation

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- Three consecutive V-types cannot occur, even in different components. -/
theorem no_three_consecutive_V {t : Fin 7} {a b c : V}
    (ha : H.IsVVertex t a) (hb : H.IsVVertex (t+1) b) (hc : H.IsVVertex (t+2) c)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction)
    (htypes : H.VTypePathRestriction) : False := by
  classical
  obtain ⟨az,p,hp⟩ := ha
  obtain ⟨bz,q,hq⟩ := hb
  obtain ⟨cz,r,hr⟩ := hc
  have ha : H.IsVVertex t a := ⟨az,p,hp⟩
  have hc : H.IsVVertex (t+2) c := ⟨cz,r,hr⟩
  have hr' : H.IsTail ((t+1)+1) r := by convert hr using 1 <;> ring
  have hab := hp.consecutive_adjacent hq hG.2 hconf hblock
  have hbc := hq.consecutive_adjacent hr' hG.2 hconf hblock
  have hj : ¬(t+2=t ∨ t+2=t-1 ∨ t+2=t+1) := by fin_cases t <;> decide
  have hac : ¬G.Adj a c := htypes.nonadjacent ha hc hj
  have hasep := hr.nonconsecutive_start_separated ha htypes hj
  obtain ⟨w,hw,haw⟩ := hp.first_plus
  obtain ⟨d,hd,hczd⟩ := hr.last_central
  have had := hp.misses_forward_extra hq hG hT hmax hab d hd
  have hbw := hq.misses_forward_extra hr' hG hT hmax hbc w (by rw [hw]; ring)
  have hbd : ¬G.Adj b d := by
    simpa using hq.miss_near 0 (Nat.zero_le _) d (Or.inr (by rw [hd]; ring))
  have hdw : G.Adj d w := hr.central_complete d w hd hczd
    (Or.inr (Or.inr (Or.inl (by rw [hw]; ring))))
  have hD : ∀x∈r.support,x≠cz → ¬G.Adj d x := by
    intro x hx hxz he
    obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hklt : k<r.length := by
      by_contra hh
      have hk : k=r.length := by omega
      exact hxz (by simpa [hk] using hkx.symm)
    exact hr.earlier_miss_central k hklt d hd (hkx.symm ▸ he.symm)
  have hW : ∀x∈r.support,¬G.Adj w x := by
    intro x hx he
    obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact hr.miss_near k hkl w (Or.inr (by rw [hw]; ring)) (hkx.symm ▸ he.symm)
  have hdanil : d.val∉(SimpleGraph.Walk.nil : G.Walk a a).support := by
    simpa using (show d.val≠a from fun hh => hp.first_outside (hh ▸ d.property))
  have hwanil : w.val∉(SimpleGraph.Walk.nil : G.Walk a a).support := by
    simpa using (show w.val≠a from fun hh => hp.first_outside (hh ▸ w.property))
  obtain ⟨R,hR,hRl,hRs⟩ := induced_three_edge_bridge r (.nil : G.Walk a a)
    hr.induced (inducedWalk_nil a) d w hczd hdw haw.symm
    (hr.core_not_mem_support d) hdanil (hr.core_not_mem_support w) hwanil hD
    (by
      intro x hx
      have hx' : x=a := by simpa using hx
      rw [hx']
      exact fun he => had he.symm)
    hW (by intro x hx hxa; simp at hx; exact (hxa hx).elim)
    (by
      intro x hx y hy
      have hy' : y=a := by simpa using hy
      rw [hy']
      exact ⟨Ne.symm (hasep x hx).1,fun he => (hasep x hx).2 he.symm⟩)
  have hno := hq.no_contact_noninitial hr' hblock (Or.inr rfl)
  have hrSuffix : ∀x∈r.support,x≠c → x∈tailRegion r := by
    intro x hx hxc
    obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    refine ⟨k,?_,hkl,hkx⟩
    by_contra hh
    have hk : k=0 := by omega
    exact hxc (by simpa [hk] using hkx.symm)
  have hbR : b∉R.support := by
    intro hh
    rcases hRs b hh with hh | hh | hh | hh
    · exact (hno b q.start_mem_support b (hrSuffix b hh hbc.ne)).1 rfl
    · have he : b=a := by simpa using hh
      exact hab.ne he.symm
    · exact hq.first_outside (hh ▸ d.property)
    · exact hq.first_outside (hh ▸ w.property)
  have hbmiss : ∀k,0<k → k<R.length → ¬G.Adj b (R.getVert k) := by
    intro k hk0 hkl he
    have hkc : R.getVert k≠c := by
      intro hh
      have hidx := hR.1.getVert_injOn hkl.le (Nat.zero_le _)
        (show R.getVert k=R.getVert 0 by simpa using hh)
      omega
    have hka : R.getVert k≠a := by
      intro hh
      have hidx := hR.1.getVert_injOn hkl.le (le_refl R.length)
        (show R.getVert k=R.getVert R.length by simpa using hh)
      omega
    rcases hRs _ (R.getVert_mem_support k) with hh | hh | hh | hh
    · exact (hno b q.start_mem_support _ (hrSuffix _ hh hkc)).2 he
    · exact hka (by simpa using hh)
    · exact hbd (hh ▸ he)
    · exact hbw (hh ▸ he)
  have heven := hG.2.even_of_external_common_neighbor R hR
    (fun he => hac he.symm) b hbR hbc hab.symm hbmiss
  obtain ⟨n,hn⟩ := hr.even_length
  obtain ⟨m,hm⟩ := heven
  simp only [SimpleGraph.Walk.length_nil] at hRl
  omega

end HeptagramBagSystem
end TwoP3
