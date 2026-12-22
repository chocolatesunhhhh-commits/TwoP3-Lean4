import TwoP3Formal.NoTailPathEnds
import TwoP3Formal.AmbientAttachments
import TwoP3Formal.TailConfinement

/-!
# Connected sets containing no tail

This proves the Appendix A.2 connected-set lemma for ambient graphs of
arbitrary order. The finite certificates only select configurations of the
seven bag indices; the main proof is an induction on unrestricted path length.
-/
namespace TwoP3
open SimpleGraph
namespace HeptagramBagSystem
variable {V : Type*} {G : SimpleGraph V} {H : HeptagramBagSystem G}

/-- An actual tail whose whole path lies in the specified vertex set. -/
def ContainsTail (H : HeptagramBagSystem G) (X : Set V) : Prop :=
  ∃ u ∈ X, ∃ t : Fin 7, ∃ v : V, ∃ p : G.Walk u v, H.IsTail t p ∧ ∀ z ∈ p.support, z ∈ X

theorem containsTail_mono (H : HeptagramBagSystem G) {X Y : Set V} (h : X ⊆ Y) :
    H.ContainsTail X → H.ContainsTail Y := by
  rintro ⟨u, hu, t, v, p, hp, hsupport⟩
  exact ⟨u, h hu, t, v, p, hp, fun z hz => h (hsupport z hz)⟩

private theorem induced_tail {u v : V} {p : G.Walk u v}
    (hp : InducedWalk p) (hn : ¬p.Nil) : InducedWalk p.tail := by
  refine ⟨hp.1.tail, ?_⟩
  intro i j hi hj hij
  rw [SimpleGraph.Walk.getVert_tail, SimpleGraph.Walk.getVert_tail] at hij
  have hlen := SimpleGraph.Walk.length_tail_add_one hn
  have hh := hp.2 (i + 1) (j + 1) (by omega) (by omega) hij
  omega

theorem single_vertex_consecutive_of_no_tail (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (v : V) (hv : v ∉ H.carrier) (hk : ¬H.IsCompleteVertex v)
    (hnt : ¬H.ContainsTail {v}) : HeptaConsecutiveSet (H.neighborIndices {v}) := by
  rcases H.single_vertex_classification hG hT hmax v hv with hc | ⟨t, hy⟩ | ⟨t, hs, _⟩
  · exact (hk hc).elim
  · exact (hnt ⟨v, rfl, t, v, .nil, H.nil_isTail_of_Y v hv t hy,
      by intro z hz; simpa using hz⟩).elim
  · refine ⟨t, ?_⟩
    intro i hi
    obtain ⟨w, hw, x, hx, hxw⟩ := (H.mem_neighborIndices {v} i).mp hi
    have hxv : x = v := hx
    simpa only [hw] using hs w (hxv ▸ hxw)

/-- Every induced path containing no tail has a consecutive core neighborhood. -/
theorem path_consecutive_of_no_tail (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {u v : V} (q : G.Walk u v) (hq : InducedWalk q)
    (hout : ∀ z ∈ q.support, z ∉ H.carrier ∧ ¬H.IsCompleteVertex z)
    (hnt : ¬H.ContainsTail {z | z ∈ q.support}) :
    HeptaConsecutiveSet (H.neighborIndices {z | z ∈ q.support}) := by
  classical
  have aux : ∀ n : ℕ, ∀ {u v : V} (q : G.Walk u v), q.length = n →
      InducedWalk q → (∀ z ∈ q.support, z ∉ H.carrier ∧ ¬H.IsCompleteVertex z) →
      (¬H.ContainsTail {z | z ∈ q.support}) →
      HeptaConsecutiveSet (H.neighborIndices {z | z ∈ q.support}) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u v q hlen hq hout hnt
      by_cases hn : q.Nil
      · cases q with
        | nil =>
          simpa only [SimpleGraph.Walk.support_nil, List.mem_singleton] using
            H.single_vertex_consecutive_of_no_tail hG hT hmax u
              (hout u (by simp)).1 (hout u (by simp)).2
              (by simpa only [SimpleGraph.Walk.support_nil, List.mem_singleton] using hnt)
        | cons hadj q => simp at hn
      · let L := q.reverse.tail.reverse
        let R := q.tail
        have hnrev : ¬q.reverse.Nil := by
          simpa only [SimpleGraph.Walk.nil_iff_length_eq,
            SimpleGraph.Walk.length_reverse] using hn
        have htail := SimpleGraph.Walk.length_tail_add_one hn
        have htailrev := SimpleGraph.Walk.length_tail_add_one hnrev
        have hpos : 0 < q.length := by omega
        have hltR : R.length < n := by dsimp [R]; omega
        have hltL : L.length < n := by
          simp only [L, SimpleGraph.Walk.length_reverse]
          simp only [SimpleGraph.Walk.length_reverse] at htailrev
          omega
        have hsplitR : ∀ z ∈ q.support, z = u ∨ z ∈ R.support := by
          intro z hz
          rw [← q.cons_support_tail hn] at hz
          simpa only [R, List.mem_cons] using hz
        have hsplitL : ∀ z ∈ q.support, z = v ∨ z ∈ L.support := by
          intro z hz
          have hz' : z ∈ q.reverse.support := by
            simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz
          rw [← q.reverse.cons_support_tail hnrev] at hz'
          simpa only [L, List.mem_cons, SimpleGraph.Walk.support_reverse,
            List.mem_reverse] using hz'
        have hRsub : ∀ z ∈ R.support, z ∈ q.support := by
          intro z hz
          rw [← q.cons_support_tail hn]
          exact List.mem_cons_of_mem u hz
        have hLsub : ∀ z ∈ L.support, z ∈ q.support := by
          intro z hz
          have hz' : z ∈ q.reverse.tail.support := by
            simpa only [L, SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz
          have hz'' : z ∈ q.reverse.support := by
            rw [← q.reverse.cons_support_tail hnrev]
            exact List.mem_cons_of_mem v hz'
          simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz''
        let A := H.neighborIndices {z | z ∈ L.support}
        let B := H.neighborIndices {z | z ∈ R.support}
        have hA : HeptaConsecutiveSet A :=
          ih L.length hltL L rfl (induced_tail hq.reverse hnrev).reverse
            (fun z hz => hout z (hLsub z hz))
            (fun h => hnt (H.containsTail_mono (fun z hz => hLsub z hz) h))
        have hB : HeptaConsecutiveSet B :=
          ih R.length hltR R rfl (induced_tail hq hn)
            (fun z hz => hout z (hRsub z hz))
            (fun h => hnt (H.containsTail_mono (fun z hz => hRsub z hz) h))
        have hcover : H.neighborIndices {z | z ∈ q.support} = A ∪ B := by
          apply Finset.Subset.antisymm
          · intro i hi
            obtain ⟨a, ha, z, hz, hza⟩ := (H.mem_neighborIndices _ i).mp hi
            apply Finset.mem_union.mpr
            rcases hsplitR z hz with hzu | hzR
            · exact Or.inl ((H.mem_neighborIndices _ i).mpr
                ⟨a, ha, u, L.start_mem_support, hzu ▸ hza⟩)
            · exact Or.inr ((H.mem_neighborIndices _ i).mpr ⟨a, ha, z, hzR, hza⟩)
          · intro i hi
            rcases Finset.mem_union.mp hi with hiA | hiB
            · exact H.neighborIndices_mono (fun z hz => hLsub z hz) hiA
            · exact H.neighborIndices_mono (fun z hz => hRsub z hz) hiB
        have hends : H.PathLabelEnds q A B := by
          refine ⟨hcover, ?_, ?_, ?_, ?_⟩
          · intro i hiA hiB
            obtain ⟨a, ha, z, hz, hza⟩ := (H.mem_neighborIndices _ i).mp hiA
            have hzu : z = u := by
              rcases hsplitR z (hLsub z hz) with h | h
              · exact h
              · exact (hiB ((H.mem_neighborIndices _ i).mpr ⟨a, ha, z, h, hza⟩)).elim
            exact ⟨a, ha, hzu ▸ hza⟩
          · intro i hiB hiA
            obtain ⟨a, ha, z, hz, hza⟩ := (H.mem_neighborIndices _ i).mp hiB
            have hzv : z = v := by
              rcases hsplitL z (hRsub z hz) with h | h
              · exact h
              · exact (hiA ((H.mem_neighborIndices _ i).mpr ⟨a, ha, z, h, hza⟩)).elim
            exact ⟨a, ha, hzv ▸ hza⟩
          · intro w hw z hz hzu hzw
            exact hw ((H.mem_neighborIndices _ _).mpr
              ⟨w, rfl, z, (hsplitR z hz).resolve_left hzu, hzw⟩)
          · intro w hw z hz hzv hzw
            exact hw ((H.mem_neighborIndices _ _).mpr
              ⟨w, rfl, z, (hsplitL z hz).resolve_left hzv, hzw⟩)
        rw [hcover]
        by_contra hbad
        obtain ⟨t, ht | ht⟩ := hends.tail_of_nonconsecutive hG.2 hq
          (fun z hz => (hout z hz).1) hpos hA hB hbad
        · exact hnt ⟨u, q.start_mem_support, t, v, q, ht, fun _ hz => hz⟩
        · exact hnt ⟨v, q.end_mem_support, t, u, q.reverse, ht, by
            intro z hz
            simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz⟩
  exact aux q.length q rfl hq hout hnt

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem consecutive_iff_no_opposites : ∀ A : Finset (Fin 7),
    HeptaConsecutiveSet A ↔ ∀ i ∈ A, ∀ j ∈ A, ¬HeptaOpposite i j := by
  decide +kernel

/-- The path theorem passes to arbitrary connected sets by shortest paths. -/
theorem connected_indices_consecutive (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (X : Set V) (hconn : (G.induce X).Preconnected)
    (hout : ∀ z ∈ X, z ∉ H.carrier ∧ ¬H.IsCompleteVertex z)
    (hnt : ¬H.ContainsTail X) : HeptaConsecutiveSet (H.neighborIndices X) := by
  apply (consecutive_iff_no_opposites _).mpr
  intro i hi j hj
  obtain ⟨a, ha, x, hx, hxa⟩ := (H.mem_neighborIndices X i).mp hi
  obtain ⟨b, hb, y, hy, hyb⟩ := (H.mem_neighborIndices X j).mp hj
  obtain ⟨p, hp⟩ := (hconn ⟨x, hx⟩ ⟨y, hy⟩).exists_walk_length_eq_dist
  let q := p.map (SimpleGraph.Embedding.induce X).toHom
  have hq : InducedWalk q :=
    (inducedWalk_of_length_eq_dist p hp).map (SimpleGraph.Embedding.induce X)
  have hqsub : ∀ z ∈ q.support, z ∈ X := by
    intro z hz
    obtain ⟨k, hk, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    have heq : (p.getVert k).val = z := by
      simpa only [q, walk_getVert_map] using hk
    exact heq ▸ (p.getVert k).property
  have houtq : ∀ z ∈ q.support, z ∉ H.carrier ∧ ¬H.IsCompleteVertex z :=
    fun z hz => hout z (hqsub z hz)
  have hntq : ¬H.ContainsTail {z | z ∈ q.support} :=
    fun hc => hnt (H.containsTail_mono (fun z hz => hqsub z hz) hc)
  have hc := H.path_consecutive_of_no_tail hG hT hmax q hq houtq hntq
  exact (consecutive_iff_no_opposites _).mp hc i
    ((H.mem_neighborIndices _ i).mpr ⟨a, ha, x, q.start_mem_support, hxa⟩) j
    ((H.mem_neighborIndices _ j).mpr ⟨b, hb, y, q.end_mem_support, hyb⟩)

/-- Appendix A.2, Lemma `6.4`: a connected set outside the core and its complete
vertices, containing no tail, meets at most three consecutive core bags. -/
theorem no_tail_confinement (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (X : Set V) (hconn : (G.induce X).Connected)
    (hout : ∀ z ∈ X, z ∉ H.carrier ∧ ¬H.IsCompleteVertex z)
    (hnt : ¬H.ContainsTail X) :
    ∃ r : Fin 7, ∀ w : H.carrier,
      (∃ x ∈ X, G.Adj x w) → ThreeConsecutive r (H.bag w) := by
  obtain ⟨r, hr⟩ := H.connected_indices_consecutive hG hT hmax X hconn.preconnected hout hnt
  exact ⟨r, fun w hw => hr _ ((H.mem_neighborIndices X _).mpr ⟨w, rfl, hw⟩)⟩

/-- The contrapositive form used by Appendix A.3 supplies a contained tail,
including its actual path and its starting vertex in the connected set. -/
theorem find_tail_of_not_consecutive (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (X : Set V) (hconn : (G.induce X).Connected)
    (hout : ∀ z ∈ X, z ∉ H.carrier ∧ ¬H.IsCompleteVertex z)
    (hbad : ¬∃ r : Fin 7, ∀ w : H.carrier,
      (∃ x ∈ X, G.Adj x w) → ThreeConsecutive r (H.bag w)) :
    ∃ u ∈ X, ∃ t : Fin 7, ∃ v : V, ∃ p : G.Walk u v, H.IsTail t p ∧ ∀ z ∈ p.support, z ∈ X := by
  by_contra hnt
  exact hbad (H.no_tail_confinement hG hT hmax X hconn hout hnt)

/-- The global non-V-vertex specialization, used by the cutset construction. -/
theorem noVConfinement (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal) :
    NoVConfinement H := by
  intro X hconn hout
  apply H.no_tail_confinement hG hT hmax X hconn
    (fun z hz => ⟨(hout z hz).1, (hout z hz).2.1⟩)
  rintro ⟨u, hu, t, v, p, hp, _⟩
  exact (hout u hu).2.2 t ⟨v, p, hp⟩

end HeptagramBagSystem
end TwoP3
