import TwoP3Formal.T11Attachments
import TwoP3Formal.T11CliquePairs
import TwoP3Formal.PathParity

/-!
# Connected attachments to maximal `T11` bags

The proof works with induced paths of arbitrary length. A finite lemma about
two cliques in the fixed graph `T11` supplies opposite-parity closures. The
actual path parity and the passage from paths to connected sets are general
Lean proofs; no bound on the order of the ambient graph is imposed.
-/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

private theorem inducedWalk_tail {u v : V} {p : G.Walk u v}
    (hp : InducedWalk p) (hn : ¬p.Nil) : InducedWalk p.tail := by
  refine ⟨hp.1.tail, ?_⟩
  intro i j hi hj hij
  rw [SimpleGraph.Walk.getVert_tail, SimpleGraph.Walk.getVert_tail] at hij
  have hlen := SimpleGraph.Walk.length_tail_add_one hn
  have hh := hp.2 (i + 1) (j + 1) (by omega) (by omega) hij
  omega

private theorem inducedWalk_cons_of_support {u v w : V} {p : G.Walk u v}
    (hp : InducedWalk p) (hwu : G.Adj w u) (hw : w ∉ p.support)
    (hmiss : ∀ z, z ∈ p.support → z ≠ u → ¬G.Adj w z) :
    InducedWalk (p.cons hwu) := by
  apply hp.cons hwu hw
  intro i hi0 hil
  apply hmiss _ (p.getVert_mem_support i)
  intro heq
  have hh := hp.1.getVert_injOn hil (show 0 ≤ p.length by omega)
    (by simpa only [SimpleGraph.Walk.getVert_zero] using heq)
  omega

namespace T11BagSystem

/-- The bag labels with a neighbor in a prescribed vertex set. -/
noncomputable def neighborLabels (S : T11BagSystem G) (X : Set V) : Finset (Fin 11) := by
  classical
  exact Finset.univ.filter (fun i => ∃ a : S.carrier,
    S.bag a = i ∧ ∃ x ∈ X, G.Adj x a)

@[simp] theorem mem_neighborLabels (S : T11BagSystem G) (X : Set V) (i : Fin 11) :
    i ∈ S.neighborLabels X ↔ ∃ a : S.carrier,
      S.bag a = i ∧ ∃ x ∈ X, G.Adj x a := by
  classical
  simp [neighborLabels]

theorem neighborLabels_mono (S : T11BagSystem G) {X Y : Set V} (h : X ⊆ Y) :
    S.neighborLabels X ⊆ S.neighborLabels Y := by
  intro i hi
  obtain ⟨a, ha, x, hx, hxa⟩ := (S.mem_neighborLabels X i).mp hi
  exact (S.mem_neighborLabels Y i).mpr ⟨a, ha, x, h hx, hxa⟩

/-- The single-vertex theorem expressed on the fixed set of eleven bag labels. -/
theorem single_vertex_label_clique (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal) {v : V}
    (hv : v ∉ S.carrier) (hvK : v ∉ S.completeSet) :
    T11.IsClique (S.neighborLabels {v} : Set (Fin 11)) := by
  intro i hi j hj hij
  obtain ⟨a, ha, x, hx, hxa⟩ := (S.mem_neighborLabels {v} i).mp hi
  obtain ⟨b, hb, y, hy, hyb⟩ := (S.mem_neighborLabels {v} j).mp hj
  have hx' : x = v := hx
  have hy' : y = v := hy
  subst x
  subst y
  rcases S.single_vertex_attachment hG hmax hv hvK hxa hyb with hab | heq
  · simpa only [ha, hb] using (S.adj_iff a b).mp hab
  · exact (hij (ha.symm.trans (heq.trans hb))).elim

/-- Two clique parts of a path attachment cannot have a nonclique union when
exclusive labels attach only at the opposite ends of the path. -/
theorem clique_union_of_path_ends (S : T11BagSystem G)
    (hG : OddHoleFree G) {u v : V} (q : G.Walk u v) (hq : InducedWalk q)
    (hout : ∀ z ∈ q.support, z ∉ S.carrier)
    (A B : Finset (Fin 11))
    (hA : T11.IsClique (A : Set (Fin 11))) (hB : T11.IsClique (B : Set (Fin 11)))
    (hcover : S.neighborLabels {z | z ∈ q.support} = A ∪ B)
    (hleft : ∀ i ∈ A, i ∉ B → ∃ a : S.carrier, S.bag a = i ∧ G.Adj u a ∧
      ∀ z ∈ q.support, z ≠ u → ¬G.Adj z a)
    (hright : ∀ i ∈ B, i ∉ A → ∃ a : S.carrier, S.bag a = i ∧ G.Adj v a ∧
      ∀ z ∈ q.support, z ≠ v → ¬G.Adj z a) :
    T11.IsClique (S.neighborLabels {z | z ∈ q.support} : Set (Fin 11)) := by
  classical
  rw [hcover]
  by_contra hn
  obtain ⟨w, hw⟩ := T11_clique_pair_witness A B hA hB hn
  rcases hw with ⟨haA, haB, hbB, hbA, hab, hcA, hcB, hdA, hdB, heA, heB,
    hac, hbc, had, hde, heb, hae, hdb⟩
  obtain ⟨a, hba, hua, hamiss⟩ := hleft w.a haA haB
  obtain ⟨b, hbb, hvb, hbmiss⟩ := hright w.b hbB hbA
  have habG : ¬G.Adj a b := by
    intro h
    exact hab (by simpa only [hba, hbb] using (S.adj_iff a b).mp h)
  have habne : a.val ≠ b.val := by
    intro h
    have heq := congrArg S.bag (Subtype.ext h : a = b)
    have hwab : w.a = w.b := by simpa only [hba, hbb] using heq
    exact haB (hwab.symm ▸ hbB)
  have haout : a.val ∉ q.support := fun h => hout a h a.property
  have hbout : b.val ∉ q.support := fun h => hout b h b.property
  let q' := q.reverse.cons hvb.symm
  have hq' : InducedWalk q' := by
    apply inducedWalk_cons_of_support hq.reverse hvb.symm (by simpa using hbout)
    intro z hz hzv hzb
    exact hbmiss z (by simpa using hz) hzv hzb.symm
  let p := q'.reverse.cons hua.symm
  have hp : InducedWalk p := by
    apply inducedWalk_cons_of_support hq'.reverse hua.symm
    · simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse, q',
        SimpleGraph.Walk.support_cons, List.mem_cons, not_or] using And.intro habne haout
    · intro z hz hzu haz
      have hz' : z = b.val ∨ z ∈ q.support := by
        simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse, q',
          SimpleGraph.Walk.support_cons, List.mem_cons] using hz
      rcases hz' with rfl | hzq
      · exact habG haz
      · exact hamiss z hzq hzu haz.symm
  have hpsupp : ∀ z, z ∈ p.support → z = a.val ∨ z = b.val ∨ z ∈ q.support := by
    intro z hz
    simpa only [p, q', SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_reverse,
      List.mem_reverse, List.mem_cons] using hz
  have outside_closure (r : S.carrier) (hrA : S.bag r ∉ A) (hrB : S.bag r ∉ B) :
      r.val ∉ p.support ∧
      (∀ i, 0 < i → i < p.length → ¬G.Adj r (p.getVert i)) := by
    have hneq_a : r.val ≠ a.val := by
      intro h
      have heq := congrArg S.bag (Subtype.ext h : r = a)
      exact hrA (heq.symm ▸ hba.symm ▸ haA)
    have hneq_b : r.val ≠ b.val := by
      intro h
      have heq := congrArg S.bag (Subtype.ext h : r = b)
      exact hrB (heq.symm ▸ hbb.symm ▸ hbB)
    have hrq : r.val ∉ q.support := fun h => hout r h r.property
    have hrmiss : ∀ z ∈ q.support, ¬G.Adj r z := by
      intro z hz hrz
      have hm : S.bag r ∈ S.neighborLabels {z | z ∈ q.support} :=
        (S.mem_neighborLabels _ _).mpr ⟨r, rfl, z, hz, hrz.symm⟩
      rw [hcover, Finset.mem_union] at hm
      exact hm.elim hrA hrB
    refine ⟨?_, ?_⟩
    · intro hrp
      exact (hpsupp r hrp).elim hneq_a (fun h => h.elim hneq_b hrq)
    · intro i hi0 hil hri
      rcases hpsupp (p.getVert i) (p.getVert_mem_support i) with hia | hib | hiq
      · have h := hp.1.getVert_injOn hil.le (show 0 ≤ p.length by omega)
          (by simpa only [SimpleGraph.Walk.getVert_zero] using hia)
        omega
      · have h := hp.1.getVert_injOn hil.le (show p.length ≤ p.length by rfl)
          (by simpa only [SimpleGraph.Walk.getVert_length] using hib)
        omega
      · exact hrmiss _ hiq hri
  obtain ⟨c, hcb⟩ := S.surjective w.c
  obtain ⟨d, hdbag⟩ := S.surjective w.d
  obtain ⟨e, hebag⟩ := S.surjective w.e
  have hc := outside_closure c (by simpa only [hcb] using hcA) (by simpa only [hcb] using hcB)
  have hd := outside_closure d (by simpa only [hdbag] using hdA) (by simpa only [hdbag] using hdB)
  have he := outside_closure e (by simpa only [hebag] using heA) (by simpa only [hebag] using heB)
  have hc_a : G.Adj c a := (S.adj_iff c a).mpr (by simpa only [hcb, hba] using hac.symm)
  have hc_b : G.Adj c b := (S.adj_iff c b).mpr (by simpa only [hcb, hbb] using hbc.symm)
  have hpar := hG.even_of_external_common_neighbor p hp habG c hc.1 hc_a hc_b hc.2
  have ha_d : G.Adj a d := (S.adj_iff a d).mpr (by simpa only [hba, hdbag] using had)
  have hd_e : G.Adj d e := (S.adj_iff d e).mpr (by simpa only [hdbag, hebag] using hde)
  have he_b : G.Adj e b := (S.adj_iff e b).mpr (by simpa only [hebag, hbb] using heb)
  have ha_e : ¬G.Adj a e := by
    intro h
    exact hae (by simpa only [hba, hebag] using (S.adj_iff a e).mp h)
  have hd_b : ¬G.Adj d b := by
    intro h
    exact hdb (by simpa only [hdbag, hbb] using (S.adj_iff d b).mp h)
  have hopp := hG.odd_of_external_three_edge_closure p hp d e hd.1 he.1
    ha_d hd_e he_b ha_e hd_b hd.2 he.2
  exact (Nat.not_even_iff_odd.mpr hopp) hpar

/-- The neighborhood of every induced external path meets pairwise complete
bags. This is an induction on path length, with no bound on that length. -/
theorem path_label_clique (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal)
    {u v : V} (q : G.Walk u v) (hq : InducedWalk q)
    (hout : ∀ z ∈ q.support, z ∉ S.carrier ∧ z ∉ S.completeSet) :
    T11.IsClique (S.neighborLabels {z | z ∈ q.support} : Set (Fin 11)) := by
  classical
  have aux : ∀ n : ℕ, ∀ {u v : V} (q : G.Walk u v), q.length = n →
      InducedWalk q → (∀ z ∈ q.support, z ∉ S.carrier ∧ z ∉ S.completeSet) →
      T11.IsClique (S.neighborLabels {z | z ∈ q.support} : Set (Fin 11)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u v q hlen hq hout
      by_cases hn : q.Nil
      · cases q with
        | nil =>
          simpa only [SimpleGraph.Walk.support_nil, List.mem_singleton] using
            S.single_vertex_label_clique hG hmax
              (hout u (by simp)).1 (hout u (by simp)).2
        | cons hadj q => simp at hn
      · let L := q.reverse.tail.reverse
        let R := q.tail
        have hnrev : ¬q.reverse.Nil := by
          simpa only [SimpleGraph.Walk.nil_iff_length_eq,
            SimpleGraph.Walk.length_reverse] using hn
        have htail := SimpleGraph.Walk.length_tail_add_one hn
        have htailrev := SimpleGraph.Walk.length_tail_add_one hnrev
        have hltR : R.length < n := by
          dsimp [R]
          omega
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
        let A := S.neighborLabels {z | z ∈ L.support}
        let B := S.neighborLabels {z | z ∈ R.support}
        have hA : T11.IsClique (A : Set (Fin 11)) :=
          ih L.length hltL L rfl (inducedWalk_tail hq.reverse hnrev).reverse
            (fun z hz => hout z (hLsub z hz))
        have hB : T11.IsClique (B : Set (Fin 11)) :=
          ih R.length hltR R rfl (inducedWalk_tail hq hn)
            (fun z hz => hout z (hRsub z hz))
        have hcover : S.neighborLabels {z | z ∈ q.support} = A ∪ B := by
          apply Finset.Subset.antisymm
          · intro i hi
            obtain ⟨a, ha, z, hz, hza⟩ := (S.mem_neighborLabels _ i).mp hi
            apply Finset.mem_union.mpr
            rcases hsplitR z hz with hzu | hzR
            · exact Or.inl ((S.mem_neighborLabels _ i).mpr
                ⟨a, ha, u, L.start_mem_support, hzu ▸ hza⟩)
            · exact Or.inr ((S.mem_neighborLabels _ i).mpr ⟨a, ha, z, hzR, hza⟩)
          · intro i hi
            rcases Finset.mem_union.mp hi with hiA | hiB
            · exact S.neighborLabels_mono (fun z hz => hLsub z hz) hiA
            · exact S.neighborLabels_mono (fun z hz => hRsub z hz) hiB
        apply S.clique_union_of_path_ends hG.2 q hq (fun z hz => (hout z hz).1)
          A B hA hB hcover
        · intro i hiA hiB
          obtain ⟨a, hba, z, hz, hza⟩ := (S.mem_neighborLabels _ i).mp hiA
          have hmiss : ∀ x ∈ R.support, ¬G.Adj x a := by
            intro x hx hxa
            exact hiB ((S.mem_neighborLabels _ i).mpr ⟨a, hba, x, hx, hxa⟩)
          have hzu : z = u := by
            rcases hsplitR z (hLsub z hz) with h | h
            · exact h
            · exact (hmiss z h hza).elim
          refine ⟨a, hba, hzu ▸ hza, ?_⟩
          intro x hx hxu
          exact hmiss x ((hsplitR x hx).resolve_left hxu)
        · intro i hiB hiA
          obtain ⟨a, hba, z, hz, hza⟩ := (S.mem_neighborLabels _ i).mp hiB
          have hmiss : ∀ x ∈ L.support, ¬G.Adj x a := by
            intro x hx hxa
            exact hiA ((S.mem_neighborLabels _ i).mpr ⟨a, hba, x, hx, hxa⟩)
          have hzv : z = v := by
            rcases hsplitL z (hRsub z hz) with h | h
            · exact h
            · exact (hmiss z h hza).elim
          refine ⟨a, hba, hzv ▸ hza, ?_⟩
          intro x hx hxv
          exact hmiss x ((hsplitL x hx).resolve_left hxv)
  exact aux q.length q rfl hq hout

/-- The bag labels met by any connected external set form a clique in `T11`. -/
theorem connected_label_clique (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal) (X : Set V)
    (hconn : (G.induce X).Preconnected)
    (hout : ∀ z ∈ X, z ∉ S.carrier ∧ z ∉ S.completeSet) :
    T11.IsClique (S.neighborLabels X : Set (Fin 11)) := by
  intro i hi j hj hij
  obtain ⟨a, ha, x, hx, hxa⟩ := (S.mem_neighborLabels X i).mp hi
  obtain ⟨b, hb, y, hy, hyb⟩ := (S.mem_neighborLabels X j).mp hj
  obtain ⟨p, hp⟩ := (hconn ⟨x, hx⟩ ⟨y, hy⟩).exists_walk_length_eq_dist
  let q := p.map (SimpleGraph.Embedding.induce X).toHom
  have hq : InducedWalk q :=
    (inducedWalk_of_length_eq_dist p hp).map (SimpleGraph.Embedding.induce X)
  have houtq : ∀ z ∈ q.support, z ∉ S.carrier ∧ z ∉ S.completeSet := by
    intro z hz
    obtain ⟨k, hk, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    have heq : (p.getVert k).val = z := by
      simpa only [q, walk_getVert_map] using hk
    exact hout z (heq ▸ (p.getVert k).property)
  have hc := S.path_label_clique hG hmax q hq houtq
  exact hc ((S.mem_neighborLabels _ i).mpr ⟨a, ha, x, q.start_mem_support, hxa⟩)
    ((S.mem_neighborLabels _ j).mpr ⟨b, hb, y, q.end_mem_support, hyb⟩) hij

/-- Claim `clm:t11-connected` from the manuscript, for arbitrary connected
sets outside the maximal bags and their complete neighborhood. -/
theorem connected_attachment (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal) (X : Set V)
    (hconn : (G.induce X).Connected)
    (hout : ∀ z ∈ X, z ∉ S.carrier ∧ z ∉ S.completeSet)
    {a b : S.carrier}
    (ha : ∃ x ∈ X, G.Adj x a) (hb : ∃ x ∈ X, G.Adj x b) :
    G.Adj a b ∨ S.bag a = S.bag b := by
  by_cases hab : S.bag a = S.bag b
  · exact Or.inr hab
  · apply Or.inl
    apply (S.adj_iff a b).mpr
    apply S.connected_label_clique hG hmax X hconn.preconnected hout
      ((S.mem_neighborLabels X _).mpr ⟨a, rfl, ha⟩)
      ((S.mem_neighborLabels X _).mpr ⟨b, rfl, hb⟩) hab

/-- The attachment of a connected external set meets at most three bags. -/
theorem connected_neighborLabels_card_le_three (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal) (X : Set V)
    (hconn : (G.induce X).Preconnected)
    (hout : ∀ z ∈ X, z ∉ S.carrier ∧ z ∉ S.completeSet) :
    (S.neighborLabels X).card ≤ 3 := by
  have h := (S.connected_label_clique hG hmax X hconn hout).card_le_cliqueNum
  simpa only [T11_clique_number] using h

end T11BagSystem
end TwoP3
