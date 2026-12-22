import TwoP3Formal.YAttachments

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

private theorem Y_miss {t : Fin 7} {u : V}
    (hy : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj u w) t)
    (w : H.carrier) (hw : ¬YSupport t (H.bag w)) : ¬G.Adj u w :=
  fun hh => hw ((hy.support (H.bag w)).mp ⟨w,rfl,hh⟩)

/-- Adjacent same-type Y-vertices must share an opposite-bag neighbor. -/
theorem Y_common_opposite {t : Fin 7} {u v : V}
    (hu : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj u w) t)
    (hv : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) t)
    (hG : OddHoleFree G) (huv : G.Adj u v) :
    ∃a : H.carrier,H.bag a=t-3 ∧ G.Adj u a ∧ G.Adj v a := by
  classical
  by_contra hn
  obtain ⟨a,ha,hua⟩ := (hu.support (t-3)).mpr (Or.inr (Or.inr rfl))
  obtain ⟨b,hb,hvb⟩ := (hv.support (t+3)).mpr (Or.inr (Or.inl rfl))
  have hva : ¬G.Adj v a := fun hh => hn ⟨a,ha,hua,hh⟩
  have hub : ¬G.Adj u b := by
    intro hh
    obtain ⟨c,hc,hvc⟩ := (hv.support (t-3)).mpr (Or.inr (Or.inr rfl))
    have hbc := (hv.opposite_complete c b hc hvc hb hvb).symm
    have huc : G.Adj u c := by
      by_contra huc
      exact hu.plus_misses_minus b c hb hh hc huc hbc
    exact hn ⟨c,hc,huc,hvc⟩
  have hab : ¬G.Adj a b := hu.minus_misses_plus a b ha hua hb hub
  obtain ⟨c,hc,hbc⟩ := (H.axioms.linked_distance_two (t+3)).1 b hb
  have hc' : H.bag c=t-2 := by rw [hc]; fin_cases t <;> decide
  have hac : G.Adj a c := by
    by_contra hh
    exact H.axioms.miss_triangle (t+3) b a c hb
      (by rw [ha]; fin_cases t <;> decide) hc (fun he => hab he.symm) hh hbc
  have huc := Y_miss hu c (by rw [hc']; fin_cases t <;> decide)
  have hvc := Y_miss hv c (by rw [hc']; fin_cases t <;> decide)
  exact hG.no_five_cycle u v b c a huv hvb hbc hac.symm hua.symm
    hub huc hvc hva (fun hh => hab hh.symm)

/-- Adjacent same-type Y-vertices also share a central-bag neighbor. -/
theorem Y_common_central {t : Fin 7} {u v : V}
    (hu : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj u w) t)
    (hv : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) t)
    (hG : OddHoleFree G) (huv : G.Adj u v) :
    ∃a : H.carrier,H.bag a=t ∧ G.Adj u a ∧ G.Adj v a := by
  classical
  by_contra hn
  obtain ⟨a,ha,hua⟩ := (hu.support t).mpr (Or.inl rfl)
  obtain ⟨b,hb,hvb⟩ := (hv.support t).mpr (Or.inl rfl)
  have hva : ¬G.Adj v a := fun hh => hn ⟨a,ha,hua,hh⟩
  have hub : ¬G.Adj u b := fun hh => hn ⟨b,hb,hh,hvb⟩
  obtain ⟨c,hc⟩ := H.axioms.bag_surjective (t-1)
  have hac := hu.central_complete a c ha hua (Or.inr (Or.inl hc))
  have hbc := hv.central_complete b c hb hvb (Or.inr (Or.inl hc))
  have huc := Y_miss hu c (by rw [hc]; fin_cases t <;> decide)
  have hvc := Y_miss hv c (by rw [hc]; fin_cases t <;> decide)
  have hab : ¬G.Adj a b := H.axioms.same_bag_nonadjacent a b (ha.trans hb.symm)
  exact hG.no_five_cycle u v b c a huv hvb hbc hac.symm hua.symm
    hub huc hvc hva (fun hh => hab hh.symm)

/-- Manuscript Lemma 6.2: the Y-vertices of each fixed type form a stable set. -/
theorem Y_same_type_nonadjacent {t : Fin 7} {u v : V}
    (hu : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj u w) t)
    (hv : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) t)
    (hG : Admissible G) : ¬G.Adj u v := by
  intro huv
  obtain ⟨a,ha,hua,hva⟩ := Y_common_central hu hv hG.2 huv
  obtain ⟨b,hb,hub,hvb⟩ := Y_common_opposite hu hv hG.2 huv
  obtain ⟨c,hc,huc⟩ := (hu.support (t+3)).mpr (Or.inr (Or.inl rfl))
  have hbc := hu.opposite_complete b c hb hub hc huc
  have hvc : G.Adj v c := by
    by_contra hvc
    exact hv.minus_misses_plus b c hb hvb hc hvc hbc
  obtain ⟨d,hd,hdc⟩ := (H.axioms.linked_consecutive (t+2)).2 c (by rw [hc]; ring)
  have hdb : G.Adj d b := H.axioms.close_triangle (t+2) d c b hd
    (by rw [hc]; ring) (by rw [hb]; fin_cases t <;> decide) hdc hbc.symm
  have had := hu.central_complete a d ha hua (Or.inr (Or.inr (Or.inr hd)))
  have hud := Y_miss hu d (by rw [hd]; fin_cases t <;> decide)
  have hvd := Y_miss hv d (by rw [hd]; fin_cases t <;> decide)
  have hab : ¬G.Adj a b := fun hh => H.axioms.opposite_nonadjacent b a
    (by rw [ha,hb]; ring) hh.symm
  have hac : ¬G.Adj a c := H.axioms.opposite_nonadjacent a c (by rw [hc,ha])
  let e := coP3EmbeddingOfTriple b.val c.val a.val hbc (fun hh => hab hh.symm)
    (fun hh => hac hh.symm)
  let f := coP3EmbeddingOfTriple u v d.val huv hud hvd
  have hcross : ∀i j,G.Adj (e i) (f j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [e,f,coP3EmbeddingOfTriple,Function.Embedding.coeFn_mk,
        RelEmbedding.coe_mk,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] <;>
      first | exact hub.symm | exact hdb.symm | exact hvb.symm |
        exact hua.symm | exact had | exact hva.symm |
        exact huc.symm | exact hdc.symm | exact hvc.symm
  exact hG.1 ⟨by simpa only [forbidden_eq_join] using joinInto e f hcross⟩

end HeptagramBagSystem
end TwoP3
