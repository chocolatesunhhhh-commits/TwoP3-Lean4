import TwoP3Formal.AdjacentTypeExclusion

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- The alternate odd path through the tail of the next type. -/
theorem IsTail.consecutive_extra_path {t : Fin 7} {u s v z : V}
    {p : G.Walk u s} {q : G.Walk v z}
    (hp : H.IsTail t p) (hq : H.IsTail (t+1) q)
    (hblock : H.NonVNearPathObstruction) (huv : G.Adj u v)
    (w : H.carrier) (hw : H.bag w=t+2) (huw : ¬G.Adj u w)
    (b : H.carrier) (hb : H.bag b=t+1) (hzb : G.Adj z b) :
    ∃R : G.Walk u w.val,InducedWalk R ∧ Odd R.length ∧
      ∀x∈R.support,x=u ∨ x∈q.support ∨ x=b.val ∨ x=w.val := by
  have hno := hp.no_contact_noninitial hq hblock (Or.inr rfl)
  have hqV : ∀x∈q.support,x≠v → x∈tailRegion q := by
    intro x hx hxv
    obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    refine ⟨k,?_,hkl,hkx⟩
    by_contra hn
    have hk : k=0 := by omega
    exact hxv (by simpa [hk] using hkx.symm)
  have huq : u∉q.support := by
    intro hh
    by_cases he : u=v
    · exact huv.ne he
    · exact (hno u p.start_mem_support u (hqV u hh he)).1 rfl
  have hub : ¬G.Adj u b := by
    simpa using hp.miss_near 0 (Nat.zero_le _) b (Or.inr hb)
  let A := hq.extendedCentralPath b hzb
  have hA := hq.extendedCentralPath_induced b hb hzb
  have hAs : ∀x∈A.support,x∈q.support ∨ x=b.val := by
    intro x hx
    have hh : x=b.val ∨ x∈q.support := by
      simpa only [A,IsTail.extendedCentralPath,SimpleGraph.Walk.support_reverse,
        SimpleGraph.Walk.support_cons,List.mem_reverse,List.mem_cons] using hx
    exact hh.symm
  have huA : u∉A.support := by
    intro hh
    rcases hAs u hh with hh | hh
    · exact huq hh
    · exact hp.first_outside (hh ▸ b.property)
  let B := A.cons huv
  have hB : InducedWalk B := by
    apply hA.cons huv huA
    intro k hk0 hkl hh
    have hx := hq.extended_tailRegion_subset b hb hzb
      (show A.getVert k ∈ tailRegion A from ⟨k,hk0,hkl,rfl⟩)
    rcases hx with hb' | hq'
    · exact hub (hb' ▸ hh)
    · exact (hno u p.start_mem_support _ hq').2 hh
  have hBs : ∀x∈B.support,x=u ∨ x∈q.support ∨ x=b.val := by
    intro x hx
    have hh : x=u ∨ x∈A.support := by simpa [B] using hx
    exact hh.elim Or.inl (fun h => Or.inr (hAs x h))
  have hqw : ∀x∈q.support,¬G.Adj w x := by
    intro x hx hh
    obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact hq.miss_near k hkl w (Or.inr (by rw [hw]; ring)) (hkx.symm ▸ hh.symm)
  have hwB : w.val∉B.support := by
    intro hh
    rcases hBs w hh with hh | hh | hh
    · exact hp.first_outside (hh ▸ w.property)
    · exact hq.core_not_mem_support w hh
    · have he := congrArg H.bag (Subtype.ext hh)
      rw [hw,hb] at he
      fin_cases t <;> contradiction
  have hbw : G.Adj b w := hq.central_complete b w hb hzb
    (Or.inr (Or.inr (Or.inl (by rw [hw]; ring))))
  let R := (B.reverse.cons hbw.symm).reverse
  have hR : InducedWalk R := by
    apply InducedWalk.reverse
    apply hB.reverse.cons hbw.symm (by simpa using hwB)
    intro k hk0 hkl hh
    have hne : B.reverse.getVert k≠b.val := by
      intro he
      have he' : B.reverse.getVert k=B.reverse.getVert 0 := by simpa [B,A] using he
      have hk := hB.reverse.1.getVert_injOn hkl (Nat.zero_le _) he'
      omega
    rcases hBs _ (by simpa only [SimpleGraph.Walk.support_reverse,List.mem_reverse]
      using B.reverse.getVert_mem_support k) with hu | hq' | hb'
    · exact huw (hu ▸ hh.symm)
    · exact hqw _ hq' hh
    · exact hne hb'
  refine ⟨R,hR,?_,?_⟩
  · obtain ⟨n,hn⟩ := hq.even_length
    refine ⟨n+1,?_⟩
    simp only [R,B,A,SimpleGraph.Walk.length_reverse,SimpleGraph.Walk.length_cons,
      IsTail.extendedCentralPath_length]
    omega
  · intro x hx
    have hh : x=w.val ∨ x∈B.support := by
      simpa only [R,SimpleGraph.Walk.support_reverse,SimpleGraph.Walk.support_cons,
        List.mem_reverse,List.mem_cons] using hx
    rcases hh with hh | hh
    · exact Or.inr (Or.inr (Or.inr hh))
    · rcases hBs x hh with hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr (Or.inl hh))

end HeptagramBagSystem
end TwoP3
