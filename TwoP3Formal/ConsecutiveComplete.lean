import TwoP3Formal.ConsecutiveTypes
import TwoP3Formal.PathObstruction
import TwoP3Formal.AmbientAttachments
import TwoP3Formal.HeptagramRelabel

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

/-- The second vertex of two adjacent consecutive tail types is complete
    to their common opposite bag. -/
theorem IsTail.consecutive_second_complete {H : HeptagramBagSystem G} {t : Fin 7}
    {u s v w : V} {p : G.Walk u s} {q : G.Walk v w}
    (hp : H.IsTail t p) (hq : H.IsTail (t+1) q)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G))
    (hmax : H.IsMaximal) (huv : G.Adj u v) :
    ∀a : H.carrier, H.bag a=t-3 → G.Adj v a := by
  classical
  intro a ha
  by_contra hva
  have hnq : ¬∀z : H.carrier,
      (H.bag z=(t+1)-3 ∨ H.bag z=(t+1)+3) → G.Adj v z := by
    intro hh
    exact hva (hh a (Or.inr (by rw [ha]; fin_cases t <;> decide)))
  have huall := hp.complete_opposites_of_bags_complete (by
    intro b c hb hc
    exact (hq.complete_near_opposites hnq c b
      (Or.inr (by rw [hc]; ring))
      (Or.inr (by rw [hb]; fin_cases t <;> decide))).symm)
  have hua : G.Adj u a := huall a (Or.inl ha)
  have hvmiss : ∀c : H.carrier, H.bag c=t-1 → ¬G.Adj v c := by
    intro c hc hvc
    obtain ⟨b,hb,hub⟩ := hp.first_plus
    have hvb : ¬G.Adj v b := by
      obtain ⟨r,hr,hmiss⟩ := hq.miss_one_two
      rcases hr with hr | hr
      · have hrc : H.bag c=r := by rw [hr,hc]; ring
        exact False.elim (hmiss 0 (Nat.zero_le _) c hrc (by simpa using hvc))
      · simpa using hmiss 0 (Nat.zero_le _) b (by rw [hr,hb]; ring)
    obtain ⟨z,hz,hcz,hbz⟩ := H.axioms.common_neighbor (t+1) (t+1)
      (Or.inr (Or.inl rfl)) c b (by rw [hc]; ring) (by rw [hb]; ring)
    have hvz : ¬G.Adj v z := by
      intro hh
      have hy := (show H.IsVVertex (t+1) v from ⟨w,q,hq⟩).isY_of_central_neighbor
        hG hT hmax ⟨z,hz,hh⟩
      have hc' := (hy.support (t-1)).mp ⟨c,hc,hvc⟩
      have hbad : ¬YSupport (t+1) (t-1) := by fin_cases t <;> decide
      exact hbad hc'
    have huz : ¬G.Adj u z := by
      simpa using hp.miss_near 0 (Nat.zero_le _) z (Or.inr hz)
    have huc : ¬G.Adj u c := by
      simpa using hp.miss_near 0 (Nat.zero_le _) c (Or.inl hc)
    have hbc : ¬G.Adj b c := H.axioms.opposite_nonadjacent b c
      (by rw [hb,hc]; fin_cases t <;> decide)
    exact hG.2.no_five_cycle u b z c v hub hbz hcz.symm hvc.symm huv.symm
      huz huc hbc (fun hh => hvb hh.symm) (fun hh => hvz hh.symm)
  obtain ⟨b,hb,hvb⟩ := hq.first_minus
  have hb' : H.bag b=t-2 := by rw [hb]; ring
  have hab : ¬G.Adj a b := fun hh => hq.minus_misses_plus b a hb hvb
    (by rw [ha]; fin_cases t <;> decide) hva hh.symm
  have hub : ¬G.Adj u b := by
    intro hh
    rcases H.single_vertex_classification hG hT hmax u hp.first_outside with hk | ⟨j,hy⟩ | ⟨r,_,hc⟩
    · exact hp.first_not_complete hk
    · have hj := H.tail_type_of_Y j t hy hp
      subst j
      have hx := (hy.support (t-2)).mp ⟨b,hb',hh⟩
      have hn : ¬YSupport t (t-2) := by fin_cases t <;> decide
      exact hn hx
    · exact hab (hc a b hua hh (by rw [ha,hb']; fin_cases t <;> decide))
  obtain ⟨c,hc,hac⟩ := (H.axioms.linked_distance_two (t-3)).1 a ha
  have hc' : H.bag c=t-1 := by rw [hc]; ring
  have hbc : G.Adj b c := by
    by_contra hh
    exact H.axioms.miss_triangle (t-3) a b c ha (by rw [hb']; ring)
      hc hab hh hac
  have huc : ¬G.Adj u c := by
    simpa using hp.miss_near 0 (Nat.zero_le _) c (Or.inl hc')
  exact hG.2.no_five_cycle u v b c a huv hvb hbc hac.symm hua.symm
    hub huc (hvmiss c hc') hva (fun hh => hab hh.symm)

/-- Both consecutive V-vertices are complete to the common opposite bag. -/
theorem IsTail.consecutive_complete {H : HeptagramBagSystem G} {t : Fin 7}
    {u s v w : V} {p : G.Walk u s} {q : G.Walk v w}
    (hp : H.IsTail t p) (hq : H.IsTail (t+1) q)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G))
    (hmax : H.IsMaximal) (huv : G.Adj u v) :
    ∀a : H.carrier, H.bag a=t-3 → G.Adj u a ∧ G.Adj v a := by
  have hrp : H.reflect.IsTail (-(t+1)+1) p := by
    convert hp.reflect using 1 <;> ring
  intro a ha
  refine ⟨?_, hp.consecutive_second_complete hq hG hT hmax huv a ha⟩
  apply hq.reflect.consecutive_second_complete hrp hG hT
    ((H.isMaximal_reflect_iff).mpr hmax) huv.symm a
  change -H.bag a = -(t+1)-3
  rw [ha]
  fin_cases t <;> decide

theorem consecutive_V_adjacent_complete {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} (hu : H.IsVVertex t u) (hv : H.IsVVertex (t+1) v)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G))
    (hmax : H.IsMaximal) (hconf : NoVConfinement H)
    (hblock : H.NonVNearPathObstruction) :
    G.Adj u v ∧ ∀a : H.carrier, H.bag a=t-3 → G.Adj u a ∧ G.Adj v a := by
  obtain ⟨s,p,hp⟩ := hu
  obtain ⟨w,q,hq⟩ := hv
  have hadj := hp.consecutive_adjacent hq hG.2 hconf hblock
  exact ⟨hadj,hp.consecutive_complete hq hG hT hmax hadj⟩

end HeptagramBagSystem
end TwoP3
