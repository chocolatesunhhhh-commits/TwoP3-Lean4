import TwoP3Formal.UniqueTail
import TwoP3Formal.HeptagramSystems
import TwoP3Formal.HeptagramClassification

/-! # Preparatory claims for the specified-tail path obstruction

The initial V-vertex carries the type of an actual tail.  The neighborhood
claim below uses that tail's condition (5), rather than an untyped hat.
-/

namespace TwoP3
open SimpleGraph
namespace HeptagramBagSystem
variable {V : Type*} {G : SimpleGraph V} {H : HeptagramBagSystem G}

private theorem forward_forced : ∀t e : Fin 7,
    FullHeptagram.ForcedComplete e (t-3) (t+3) ∨
    FullHeptagram.ForcedComplete e (t+1) (t+3) := by decide +kernel

private theorem backward_forced : ∀t e : Fin 7,
    FullHeptagram.ForcedComplete e (t-3) (t+3) ∨
    FullHeptagram.ForcedComplete e (t-1) (t-3) := by decide +kernel

/-- Appendix A.3, the forward part of the V-neighbor claim. -/
theorem IsTail.forward_neighbor {t : Fin 7} {u v : V} {p : G.Walk u v}
    (hp : H.IsTail t p) (w : H.carrier) (hw : H.bag w=t+1) :
    ∃a : H.carrier, H.bag a=t+3 ∧ G.Adj u a ∧ G.Adj w a := by
  classical
  by_cases hc : BagsComplete (G.induce H.carrier) H.bag (t-3) (t+3)
  · obtain ⟨a,ha,hwa⟩ := (H.axioms.linked_distance_two (t+1)).1 w hw
    have ha' : H.bag a=t+3 := by convert ha using 1 <;> ring
    obtain ⟨b,hb,hub⟩ := hp.first_minus
    have hua : G.Adj u a := Classical.byContradiction
      (fun hn => hp.minus_misses_plus b a hb hub ha' hn (hc b a hb ha'))
    exact ⟨a,ha',hua,hwa⟩
  · obtain ⟨a,ha,hua⟩ := hp.first_plus
    have hc' := H.axioms.complete_transfer (t-3) (t+3) (t+1) (t+3) hc (forward_forced t)
    exact ⟨a,ha,hua,hc' w a hw ha⟩

/-- Appendix A.3, the reflected part of the V-neighbor claim. -/
theorem IsTail.backward_neighbor {t : Fin 7} {u v : V} {p : G.Walk u v}
    (hp : H.IsTail t p) (w : H.carrier) (hw : H.bag w=t-1) :
    ∃a : H.carrier, H.bag a=t-3 ∧ G.Adj u a ∧ G.Adj w a := by
  classical
  by_cases hc : BagsComplete (G.induce H.carrier) H.bag (t-3) (t+3)
  · obtain ⟨a,ha,haw⟩ := (H.axioms.linked_distance_two (t-3)).2 w
      (by rw [hw]; ring)
    obtain ⟨b,hb,hub⟩ := hp.first_plus
    have hua : G.Adj u a := Classical.byContradiction
      (fun hn => hp.plus_misses_minus b a hb hub ha hn (hc a b ha hb).symm)
    exact ⟨a,ha,hua,haw.symm⟩
  · obtain ⟨a,ha,hua⟩ := hp.first_minus
    have hc' := H.axioms.complete_transfer (t-3) (t+3) (t-1) (t-3) hc (backward_forced t)
    exact ⟨a,ha,hua,hc' w a hw ha⟩

theorem IsVVertex.forward_neighbor {t : Fin 7} {u : V}
    (hu : H.IsVVertex t u) (w : H.carrier) (hw : H.bag w=t+1) :
    ∃a : H.carrier, H.bag a=t+3 ∧ G.Adj u a ∧ G.Adj w a := by
  obtain ⟨v,p,hp⟩ := hu
  exact hp.forward_neighbor w hw

theorem IsVVertex.backward_neighbor {t : Fin 7} {u : V}
    (hu : H.IsVVertex t u) (w : H.carrier) (hw : H.bag w=t-1) :
    ∃a : H.carrier, H.bag a=t-3 ∧ G.Adj u a ∧ G.Adj w a := by
  obtain ⟨v,p,hp⟩ := hu
  exact hp.backward_neighbor w hw

theorem IsTail.isY_of_zero {t : Fin 7} {u v : V} {p : G.Walk u v}
    (hp : H.IsTail t p) (hG : Admissible G)
    (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal) (hzero : p.length=0) :
    IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj u w) t := by
  let e := H.vertexExtensionEmbedding u hp.first_outside
  have hc := H.axioms.single_vertex_classification
    (H.vertexExtension_admissible hG u hp.first_outside)
    (fun ⟨f⟩ => hT ⟨e.comp f⟩)
    (fun k hk => H.no_vertex_extension_of_maximal hmax u hp.first_outside
      (fun x => x.elim k H.bag) hk)
  rcases hc with hc | ⟨j,hj⟩ | ⟨s,hs,_⟩
  · exact (hp.first_not_complete hc).elim
  · have hjt := H.tail_type_of_Y j t hj hp
    exact hjt ▸ hj
  · have he : u=v := p.eq_of_length_eq_zero hzero
    obtain ⟨a,ha,hua⟩ := hp.first_plus
    obtain ⟨b,hb,hvb⟩ := hp.last_central
    have hsa := hs a hua
    have hsb := hs b (he.symm ▸ hvb)
    rw [ha] at hsa
    rw [hb] at hsb
    have impossible : ∀s t : Fin 7,
        ThreeConsecutive s t → ThreeConsecutive s (t+3) → False := by decide
    exact (impossible s t hsb hsa).elim

theorem IsVVertex.isY_of_central_neighbor {t : Fin 7} {u : V}
    (hu : H.IsVVertex t u) (hG : Admissible G)
    (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hm : H.MeetsBag u t) :
    IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj u w) t := by
  obtain ⟨v,p,hp⟩ := hu
  apply hp.isY_of_zero hG hT hmax
  by_contra hz
  obtain ⟨w,hw,huw⟩ := hm
  exact hp.earlier_miss_central 0 (by omega) w hw (by simpa using huw)

/-- The Y-neighborhood conditions force completeness of the opposite bags
at the final two-vertex configuration of Appendix A.3. -/
theorem two_Y_opposite_complete {u v : V}
    (hyu : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj u w) 0)
    (hyv : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) 4) :
    (∀w : H.carrier, (H.bag w=0 ∨ H.bag w=1) → G.Adj v w) ∧
    (∀w : H.carrier, (H.bag w=3 ∨ H.bag w=4) → G.Adj u w) ∧
    BagsComplete (G.induce H.carrier) H.bag 0 1 ∧
    BagsComplete (G.induce H.carrier) H.bag 3 4 := by
  classical
  obtain ⟨a,ha,hua⟩ := (hyu.support 0).mpr (by decide)
  obtain ⟨n1,hn1,hvn1⟩ := (hyv.support 1).mpr (by decide)
  have ha1 (w : H.carrier) (hw : H.bag w=1) : G.Adj a w :=
    hyu.central_complete a w ha hua (by rw [hw]; decide)
  have hva : G.Adj v a := Classical.byContradiction
    (fun hn => hyv.minus_misses_plus n1 a hn1 hvn1 ha hn (ha1 n1 hn1).symm)
  have hv1 (w : H.carrier) (hw : H.bag w=1) : G.Adj v w :=
    Classical.byContradiction (fun hn => hyv.plus_misses_minus a w ha hva hw hn (ha1 w hw))
  have hv0 (w : H.carrier) (hw : H.bag w=0) : G.Adj v w := by
    obtain ⟨z,hz,hwz⟩ := (H.axioms.linked_consecutive 0).1 w hw
    exact Classical.byContradiction
      (fun hn => hyv.minus_misses_plus z w hz (hv1 z hz) hw hn hwz.symm)
  obtain ⟨b,hb,hvb⟩ := (hyv.support 4).mpr (by decide)
  obtain ⟨n3,hn3,hun3⟩ := (hyu.support 3).mpr (by decide)
  have hb3 (w : H.carrier) (hw : H.bag w=3) : G.Adj b w :=
    hyv.central_complete b w hb hvb (by rw [hw]; decide)
  have hub : G.Adj u b := Classical.byContradiction
    (fun hn => hyu.plus_misses_minus n3 b hn3 hun3 hb hn (hb3 n3 hn3).symm)
  have hu3 (w : H.carrier) (hw : H.bag w=3) : G.Adj u w :=
    Classical.byContradiction (fun hn => hyu.minus_misses_plus b w hb hub hw hn (hb3 w hw))
  have hu4 (w : H.carrier) (hw : H.bag w=4) : G.Adj u w := by
    obtain ⟨z,hz,hzw⟩ := (H.axioms.linked_consecutive 3).2 w hw
    exact Classical.byContradiction
      (fun hn => hyu.plus_misses_minus z w hz (hu3 z hz) hw hn hzw)
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw
    rcases hw with hw | hw
    · exact hv0 w hw
    · exact hv1 w hw
  · intro w hw
    rcases hw with hw | hw
    · exact hu3 w hw
    · exact hu4 w hw
  · intro w z hw hz
    exact (hyv.opposite_complete z w hz (hv1 z hz) hw (hv0 w hw)).symm
  · intro w z hw hz
    exact (hyu.opposite_complete z w hz (hu4 z hz) hw (hu3 w hw)).symm

/-- Odd-hole exclusion forces completeness of both three-bag neighborhoods. -/
theorem two_Y_all_neighbor_bags {u v : V}
    (hG : OddHoleFree G) (huv : G.Adj u v)
    (hyu : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj u w) 0)
    (hyv : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) 4) :
    (∀w : H.carrier, YSupport 0 (H.bag w) → G.Adj u w) ∧
    (∀w : H.carrier, YSupport 4 (H.bag w) → G.Adj v w) := by
  classical
  obtain ⟨hv01,hu34,h01,h34⟩ := two_Y_opposite_complete hyu hyv
  have hu0 (a : H.carrier) (ha : H.bag a=0) : G.Adj u a := by
    apply Classical.byContradiction
    intro hua
    obtain ⟨b,hb⟩ := H.axioms.bag_surjective 3
    obtain ⟨c,hc,hbc,hac⟩ := H.axioms.common_neighbor 5 2 (by decide) b a hb ha
    have huc : ¬G.Adj u c := by
      intro he
      have hs := (hyu.support 2).mp ⟨c,hc,he⟩
      exact (by decide : ¬YSupport 0 2) hs
    have hvc : ¬G.Adj v c := by
      intro he
      have hs := (hyv.support 2).mp ⟨c,hc,he⟩
      exact (by decide : ¬YSupport 4 2) hs
    have hvb : ¬G.Adj v b := by
      intro he
      have hs := (hyv.support 3).mp ⟨b,hb,he⟩
      exact (by decide : ¬YSupport 4 3) hs
    exact hG.no_five_cycle u v a c b huv (hv01 a (Or.inl ha)) hac hbc.symm
      (hu34 b (Or.inl hb)).symm hua huc hvc hvb
      (H.axioms.nonadjacent_of_opposite a b (by rw [ha,hb]; decide))
  have hv4 (a : H.carrier) (ha : H.bag a=4) : G.Adj v a := by
    apply Classical.byContradiction
    intro hva
    obtain ⟨b,hb⟩ := H.axioms.bag_surjective 1
    obtain ⟨c,hc,hac,hbc⟩ := H.axioms.common_neighbor 6 2 (by decide) a b ha hb
    have hvc : ¬G.Adj v c := by
      intro he
      have hs := (hyv.support 2).mp ⟨c,hc,he⟩
      exact (by decide : ¬YSupport 4 2) hs
    have huc : ¬G.Adj u c := by
      intro he
      have hs := (hyu.support 2).mp ⟨c,hc,he⟩
      exact (by decide : ¬YSupport 0 2) hs
    have hub : ¬G.Adj u b := by
      intro he
      have hs := (hyu.support 1).mp ⟨b,hb,he⟩
      exact (by decide : ¬YSupport 0 1) hs
    exact hG.no_five_cycle v u a c b huv.symm (hu34 a (Or.inr ha)) hac hbc.symm
      (hv01 b (Or.inr hb)).symm hva hvc huc hub
      (H.axioms.nonadjacent_of_opposite a b (by rw [ha,hb]; decide))
  constructor
  · intro w hw
    have hi : H.bag w=0 ∨ H.bag w=3 ∨ H.bag w=4 := by
      exact (show ∀i : Fin 7, YSupport 0 i ↔ i=0 ∨ i=3 ∨ i=4 from by decide) _ |>.mp hw
    rcases hi with hi | hi | hi
    · exact hu0 w hi
    · exact hu34 w (Or.inl hi)
    · exact hu34 w (Or.inr hi)
  · intro w hw
    have hi : H.bag w=4 ∨ H.bag w=0 ∨ H.bag w=1 := by
      exact (show ∀i : Fin 7, YSupport 4 i ↔ i=4 ∨ i=0 ∨ i=1 from by decide) _ |>.mp hw
    rcases hi with hi | hi | hi
    · exact hv4 w hi
    · exact hv01 w (Or.inl hi)
    · exact hv01 w (Or.inr hi)

private def TwoYStrong (i j : Fin 7) : Prop :=
  (i=0 ∧ (j=1 ∨ j=2 ∨ j=5 ∨ j=6)) ∨
  (j=0 ∧ (i=1 ∨ i=2 ∨ i=5 ∨ i=6)) ∨
  (i=4 ∧ (j=2 ∨ j=3 ∨ j=5 ∨ j=6)) ∨
  (j=4 ∧ (i=2 ∨ i=3 ∨ i=5 ∨ i=6)) ∨
  (i=3 ∧ j=5) ∨ (i=5 ∧ j=3) ∨ (i=6 ∧ j=1) ∨ (i=1 ∧ j=6)

private instance (i j : Fin 7) : Decidable (TwoYStrong i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

private def doubleVertexMap (H : HeptagramBagSystem G) (u v : V) :
    Option (Option H.carrier) → V
  | none => v
  | some none => u
  | some (some w) => w.val

private def doubleBag (H : HeptagramBagSystem G) : Option (Option H.carrier) → Fin 7
  | none => 6
  | some none => 5
  | some (some w) => H.bag w

private theorem two_Y_core_strong {u v : V}
    (hG : OddHoleFree G) (huv : G.Adj u v)
    (hyu : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj u w) 0)
    (hyv : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) 4)
    (a b : H.carrier) (hh : TwoYStrong (H.bag a) (H.bag b)) : G.Adj a b := by
  obtain ⟨hNu,hNv⟩ := two_Y_all_neighbor_bags hG huv hyu hyv
  obtain ⟨_,_,h01,h34⟩ := two_Y_opposite_complete hyu hyv
  have h0 (a b : H.carrier) (ha : H.bag a=0)
      (hb : H.bag b=1 ∨ H.bag b=2 ∨ H.bag b=5 ∨ H.bag b=6) : G.Adj a b := by
    apply hyu.central_complete a b ha (hNu a (by rw [ha]; decide))
    exact (show ∀i : Fin 7, (i=1 ∨ i=2 ∨ i=5 ∨ i=6) →
      i=0-2 ∨ i=0-1 ∨ i=0+1 ∨ i=0+2 from by decide) _ hb
  have h4 (a b : H.carrier) (ha : H.bag a=4)
      (hb : H.bag b=2 ∨ H.bag b=3 ∨ H.bag b=5 ∨ H.bag b=6) : G.Adj a b := by
    apply hyv.central_complete a b ha (hNv a (by rw [ha]; decide))
    exact (show ∀i : Fin 7, (i=2 ∨ i=3 ∨ i=5 ∨ i=6) →
      i=4-2 ∨ i=4-1 ∨ i=4+1 ∨ i=4+2 from by decide) _ hb
  rcases hh with hh | hh | hh | hh | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact h0 a b hh.1 hh.2
  · exact (h0 b a hh.1 hh.2).symm
  · exact h4 a b hh.1 hh.2
  · exact (h4 b a hh.1 hh.2).symm
  · exact H.axioms.complete_two_of_complete_left 3 h34 a b ha hb
  · exact (H.axioms.complete_two_of_complete_left 3 h34 b a hb ha).symm
  · exact H.axioms.complete_two_of_complete_right 6 h01 a b ha hb
  · exact (H.axioms.complete_two_of_complete_right 6 h01 b a hb ha).symm

private theorem two_Y_extension {u v : V}
    (hG : OddHoleFree G) (huv : G.Adj u v)
    (hyu : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj u w) 0)
    (hyv : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) 4) :
    FullHeptagram (G.comap (doubleVertexMap H u v)) (doubleBag H) := by
  classical
  let F := G.comap (doubleVertexMap H u v)
  obtain ⟨hNu,hNv⟩ := two_Y_all_neighbor_bags hG huv hyu hyv
  have hsu (w : H.carrier) (he : G.Adj u w) : YSupport 0 (H.bag w) :=
    (hyu.support _).mp ⟨w,rfl,he⟩
  have hsv (w : H.carrier) (he : G.Adj v w) : YSupport 4 (H.bag w) :=
    (hyv.support _).mp ⟨w,rfl,he⟩
  have hstrong (a b : Option (Option H.carrier))
      (hh : TwoYStrong (doubleBag H a) (doubleBag H b)) : F.Adj a b := by
    rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b)
    · exact ((by decide : ¬TwoYStrong 6 6) hh).elim
    · exact ((by decide : ¬TwoYStrong 6 5) hh).elim
    · exact hNv b ((show ∀i : Fin 7, TwoYStrong 6 i → YSupport 4 i from by decide) _ hh)
    · exact ((by decide : ¬TwoYStrong 5 6) hh).elim
    · exact ((by decide : ¬TwoYStrong 5 5) hh).elim
    · exact hNu b ((show ∀i : Fin 7, TwoYStrong 5 i → YSupport 0 i from by decide) _ hh)
    · exact (hNv a ((show ∀i : Fin 7, TwoYStrong i 6 → YSupport 4 i from by decide) _ hh)).symm
    · exact (hNu a ((show ∀i : Fin 7, TwoYStrong i 5 → YSupport 0 i from by decide) _ hh)).symm
    · exact two_Y_core_strong hG huv hyu hyv a b hh
  have near (a : Option (Option H.carrier)) (j : Fin 7)
      (hj : j=doubleBag H a+1 ∨ j=doubleBag H a+2 ∨
        doubleBag H a=j+1 ∨ doubleBag H a=j+2) :
      ∃b, doubleBag H b=j ∧ F.Adj a b := by
    rcases a with _ | (_ | a)
    · have hh := (show ∀j : Fin 7, (j=6+1 ∨ j=6+2 ∨ 6=j+1 ∨ 6=j+2) →
          j=5 ∨ YSupport 4 j from by decide) j hj
      rcases hh with rfl | hh
      · exact ⟨some none,rfl,huv.symm⟩
      · obtain ⟨w,hw⟩ := H.axioms.bag_surjective j
        exact ⟨some (some w),hw,hNv w (hw.symm ▸ hh)⟩
    · have hh := (show ∀j : Fin 7, (j=5+1 ∨ j=5+2 ∨ 5=j+1 ∨ 5=j+2) →
          j=6 ∨ YSupport 0 j from by decide) j hj
      rcases hh with rfl | hh
      · exact ⟨none,rfl,huv⟩
      · obtain ⟨w,hw⟩ := H.axioms.bag_surjective j
        exact ⟨some (some w),hw,hNu w (hw.symm ▸ hh)⟩
    · obtain ⟨w,hw,haw⟩ := (H.axioms.linked_of_near (H.bag a) j hj).1 a rfl
      exact ⟨some (some w),hw,haw⟩
  have old (a : Option (Option H.carrier))
      (ha : doubleBag H a≠5 ∧ doubleBag H a≠6) : ∃w,a=some (some w) := by
    rcases a with _ | (_ | a)
    · exact (ha.2 rfl).elim
    · exact (ha.1 rfl).elim
    · exact ⟨a,rfl⟩
  change FullHeptagram F (doubleBag H)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨w,hw⟩ := H.axioms.bag_surjective i
    exact ⟨some (some w),hw⟩
  · intro a b hh he
    rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b)
    · exact G.loopless v he
    · exact (by decide : ¬((6 : Fin 7)=5)) hh
    · have hs := hsv b he
      change 6=H.bag b at hh
      rw [←hh] at hs
      exact (by decide : ¬YSupport 4 6) hs
    · exact (by decide : ¬((5 : Fin 7)=6)) hh
    · exact G.loopless u he
    · have hs := hsu b he
      change 5=H.bag b at hh
      rw [←hh] at hs
      exact (by decide : ¬YSupport 0 5) hs
    · have hs := hsv a he.symm
      change H.bag a=6 at hh
      rw [hh] at hs
      exact (by decide : ¬YSupport 4 6) hs
    · have hs := hsu a he.symm
      change H.bag a=5 at hh
      rw [hh] at hs
      exact (by decide : ¬YSupport 0 5) hs
    · exact H.axioms.same_bag_nonadjacent a b hh he
  · intro a b hh he
    rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b)
    · exact G.loopless v he
    · exact (by decide : ¬((5 : Fin 7)=6+3)) hh
    · have hs := hsv b he
      change H.bag b=6+3 at hh
      rw [hh] at hs
      exact (by decide : ¬YSupport 4 (6+3)) hs
    · exact (by decide : ¬((6 : Fin 7)=5+3)) hh
    · exact G.loopless u he
    · have hs := hsu b he
      change H.bag b=5+3 at hh
      rw [hh] at hs
      exact (by decide : ¬YSupport 0 (5+3)) hs
    · have hs := hsv a he.symm
      exact (show ∀i : Fin 7, YSupport 4 i → 6≠i+3 from by decide) _ hs hh
    · have hs := hsu a he.symm
      exact (show ∀i : Fin 7, YSupport 0 i → 5≠i+3 from by decide) _ hs hh
    · exact H.axioms.opposite_nonadjacent a b hh he
  · intro i
    constructor
    · intro a ha
      exact near a (i+1) (Or.inl (by rw [ha]))
    · intro b hb
      obtain ⟨a,ha,hba⟩ := near b i (Or.inr (Or.inr (Or.inl hb)))
      exact ⟨a,ha,hba.symm⟩
  · intro i
    constructor
    · intro a ha
      exact near a (i+2) (Or.inr (Or.inl (by rw [ha])))
    · intro b hb
      obtain ⟨a,ha,hba⟩ := near b i (Or.inr (Or.inr (Or.inr hb)))
      exact ⟨a,ha,hba.symm⟩
  · intro i a b c ha hb hc hab hbc
    by_cases hi : i=0 ∨ i=1 ∨ i=2
    · have ho := (show ∀i j : Fin 7, (i=0 ∨ i=1 ∨ i=2) →
          (j=i ∨ j=i+1 ∨ j=i+2) → j≠5 ∧ j≠6 from by decide) i
      obtain ⟨a,rfl⟩ := old a (ho _ hi (Or.inl ha))
      obtain ⟨b,rfl⟩ := old b (ho _ hi (Or.inr (Or.inl hb)))
      obtain ⟨c,rfl⟩ := old c (ho _ hi (Or.inr (Or.inr hc)))
      exact H.axioms.close_triangle i a b c ha hb hc hab hbc
    · apply hstrong
      rw [ha,hc]
      exact (show ∀i : Fin 7, ¬(i=0 ∨ i=1 ∨ i=2) → TwoYStrong i (i+2) from by decide) i hi
  · intro i a b c ha hb hc hab hbc hac
    by_cases hi : i=0 ∨ i=1 ∨ i=2
    · have ho := (show ∀i j : Fin 7, (i=0 ∨ i=1 ∨ i=2) →
          (j=i ∨ j=i+1 ∨ j=i+2) → j≠5 ∧ j≠6 from by decide) i
      obtain ⟨a,rfl⟩ := old a (ho _ hi (Or.inl ha))
      obtain ⟨b,rfl⟩ := old b (ho _ hi (Or.inr (Or.inl hb)))
      obtain ⟨c,rfl⟩ := old c (ho _ hi (Or.inr (Or.inr hc)))
      exact H.axioms.miss_triangle i a b c ha hb hc hab hbc hac
    · have hh := (show ∀i : Fin 7, ¬(i=0 ∨ i=1 ∨ i=2) →
          TwoYStrong i (i+1) ∨ TwoYStrong (i+1) (i+2) from by decide) i hi
      rcases hh with hh | hh
      · exact hab (hstrong a b (by rw [ha,hb]; exact hh))
      · exact hbc (hstrong b c (by rw [hb,hc]; exact hh))
  · intro i a b c d ha hb hc hd _ _
    have hh := (show ∀i : Fin 7,
      TwoYStrong i (i+1) ∨ TwoYStrong (i+2) (i+3) from by decide) i
    rcases hh with hh | hh
    · exact Or.inl (hstrong a b (by rw [ha,hb]; exact hh))
    · exact Or.inr (hstrong c d (by rw [hc,hd]; exact hh))

/-- The last two-Y configuration enlarges a maximal heptagram and is impossible. -/
theorem not_adjacent_two_Y {u v : V}
    (hG : OddHoleFree G) (hmax : H.IsMaximal)
    (hu : u∉H.carrier) (hv : v∉H.carrier)
    (hyu : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj u w) 0)
    (hyv : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) 4) :
    ¬G.Adj u v := by
  intro huv
  have hinj : Function.Injective (doubleVertexMap H u v) := by
    intro a b he
    rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b)
    · rfl
    · exact (huv.ne he.symm).elim
    · change v=b.val at he
      exact (hv (he.symm ▸ b.property)).elim
    · exact (huv.ne he).elim
    · rfl
    · change u=b.val at he
      exact (hu (he.symm ▸ b.property)).elim
    · change a.val=v at he
      exact (hv (he ▸ a.property)).elim
    · change a.val=u at he
      exact (hu (he ▸ a.property)).elim
    · exact congrArg (some ∘ some) (Subtype.ext he)
  let e : G.comap (doubleVertexMap H u v) ↪g G := {
    toFun := doubleVertexMap H u v
    inj' := hinj
    map_rel_iff' := by intro a b; rfl }
  let iso := embeddingRangeIso e
  let H' : HeptagramBagSystem G := {
    carrier := Set.range e
    bag := fun w => doubleBag H (iso.symm w)
    axioms := (two_Y_extension hG huv hyu hyv).transport iso }
  have heq := hmax H' (by
    intro w hw
    exact ⟨some (some ⟨w,hw⟩),rfl⟩)
  have hv' : v∈H'.carrier := ⟨none,rfl⟩
  exact hv (heq ▸ hv')

end HeptagramBagSystem
end TwoP3
