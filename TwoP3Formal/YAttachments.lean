import TwoP3Formal.AmbientAttachments

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

/-- Every Y-vertex is adjacent to every vertex complete to the heptagram.
The forbidden six-vertex graph is constructed as a join of two co-P3's. -/
theorem Y_complete_to_core_complete (H : HeptagramBagSystem G)
    (hfree : ¬Nonempty (forbidden ↪g G)) {y : V} {t : Fin 7}
    (hy : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj y w) t)
    (k : V) (hk : H.IsCompleteVertex k) : G.Adj y k := by
  classical
  by_contra hyk
  obtain ⟨a, ha, hya⟩ := (hy.support t).mpr (Or.inl rfl)
  obtain ⟨b, hb, hyb⟩ := (hy.support (t+3)).mpr (Or.inr (Or.inl rfl))
  obtain ⟨c, hc, hyc⟩ := (hy.support (t-3)).mpr (Or.inr (Or.inr rfl))
  have hbc : G.Adj b c := (hy.opposite_complete c b hc hyc hb hyb).symm
  have hab : ¬G.Adj a b := H.axioms.opposite_nonadjacent a b (by rw [hb,ha])
  have hca : ¬G.Adj c a := H.axioms.opposite_nonadjacent c a (by rw [hc,ha]; ring)
  obtain ⟨d, hd, hdb⟩ := (H.axioms.linked_consecutive (t+2)).2 b
    (by rw [hb]; ring)
  have hdc : G.Adj d c := H.axioms.close_triangle (t+2) d b c hd
    (by rw [hb]; ring) (by rw [hc]; fin_cases t <;> decide) hdb hbc
  have had : G.Adj a d := hy.central_complete a d ha hya (Or.inr (Or.inr (Or.inr hd)))
  have hyd : ¬G.Adj y d := by
    intro he
    have hh := (hy.support (t+2)).mp ⟨d,hd,he⟩
    have hn : ¬YSupport t (t+2) := by fin_cases t <;> decide
    exact hn hh
  let e := coP3EmbeddingOfTriple b.val c.val a.val hbc (fun h => hab h.symm) hca
  let f := coP3EmbeddingOfTriple d.val k y (hk d).symm (fun h => hyd h.symm)
    (fun h => hyk h.symm)
  have hcross : ∀ i j, G.Adj (e i) (f j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [e,f,coP3EmbeddingOfTriple, Function.Embedding.coeFn_mk,
        RelEmbedding.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      first | exact hdb.symm | exact hyb.symm | exact (hk b).symm |
        exact had | exact hya.symm | exact (hk a).symm |
        exact hdc.symm | exact hyc.symm | exact (hk c).symm
  exact hfree ⟨by simpa only [forbidden_eq_join] using joinInto e f hcross⟩

end HeptagramBagSystem
end TwoP3
