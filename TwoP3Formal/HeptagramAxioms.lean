import TwoP3Formal.Heptagram

/-!
# The full heptagram axioms

The bag map labels every vertex of the induced seven-bag core.  Its fibers are
the bags.  `FullHeptagram` is precisely manuscript (S1)--(S6), with zero-based
indices in `Fin 7`.  The proofs below establish manuscript Lemmas 5.1 and 5.2
from those axioms, without a forbidden-subgraph or clique-number assumption.
-/

namespace TwoP3

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {b : V → Fin 7}

theorem BagsComplete.symm {i j : Fin 7} (h : BagsComplete G b i j) :
    BagsComplete G b j i := by
  intro u v hu hv
  exact (h v u hv hu).symm

theorem BagsLinked.symm {i j : Fin 7} (h : BagsLinked G b i j) :
    BagsLinked G b j i := by
  constructor
  · intro u hu
    obtain ⟨v, hv, huv⟩ := h.2 u hu
    exact ⟨v, hv, huv.symm⟩
  · intro v hv
    obtain ⟨u, hu, huv⟩ := h.1 v hv
    exact ⟨u, hu, huv.symm⟩

/-- The six heptagram axioms, stated for the induced core on all of `V`.
Disjointness of the bags is built into the bag map.  The other direction of
distance-three nonadjacency follows by symmetry of `G`. -/
structure FullHeptagram (G : SimpleGraph V) (b : V → Fin 7) : Prop where
  bag_surjective : Function.Surjective b
  same_bag_nonadjacent : ∀ u v, b u = b v → ¬ G.Adj u v
  opposite_nonadjacent : ∀ u v, b v = b u + 3 → ¬ G.Adj u v
  linked_consecutive : ∀ i, BagsLinked G b i (i + 1)
  linked_distance_two : ∀ i, BagsLinked G b i (i + 2)
  close_triangle : ∀ i u v w, b u = i → b v = i + 1 → b w = i + 2 →
    G.Adj u v → G.Adj v w → G.Adj u w
  miss_triangle : ∀ i u v w, b u = i → b v = i + 1 → b w = i + 2 →
    ¬ G.Adj u v → ¬ G.Adj v w → ¬ G.Adj u w
  cross_edges : ∀ i u v w x, b u = i → b v = i + 1 → b w = i + 2 →
    b x = i + 3 → G.Adj u w → G.Adj v x → G.Adj u v ∨ G.Adj w x

namespace FullHeptagram

/-- Cyclic relabeling preserves all six axioms. -/
theorem rotate (h : FullHeptagram G b) (r : Fin 7) :
    FullHeptagram G (fun v => b v - r) := by
  let b' : V → Fin 7 := fun v => b v - r
  have label (v : V) (i : Fin 7) (hi : b' v = i) : b v = i + r :=
    sub_eq_iff_eq_add.mp hi
  have linked (i j : Fin 7) (hh : BagsLinked G b (i + r) (j + r)) :
      BagsLinked G b' i j := by
    constructor
    · intro u hu
      obtain ⟨v, hv, huv⟩ := hh.1 u (label u i hu)
      exact ⟨v, by simp [b', hv], huv⟩
    · intro v hv
      obtain ⟨u, hu, huv⟩ := hh.2 v (label v j hv)
      exact ⟨u, by simp [b', hu], huv⟩
  change FullHeptagram G b'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨v, hv⟩ := h.bag_surjective (i + r)
    exact ⟨v, by simp [b',hv]⟩
  · intro u v huv
    exact h.same_bag_nonadjacent u v
      ((label u (b' v) huv).trans (label v (b' v) rfl).symm)
  · intro u v huv
    apply h.opposite_nonadjacent u v
    calc
      b v = (b' u + 3) + r := label v _ huv
      _ = (b' u + r) + 3 := by abel
      _ = b u + 3 := by rw [← label u (b' u) rfl]
  · intro i
    apply linked
    simpa [add_assoc,add_comm,add_left_comm] using h.linked_consecutive (i + r)
  · intro i
    apply linked
    simpa [add_assoc,add_comm,add_left_comm] using h.linked_distance_two (i + r)
  · intro i u v w hu hv hw huv hvw
    exact h.close_triangle (i+r) u v w (label u i hu)
      (by simpa [add_assoc,add_comm,add_left_comm] using label v (i+1) hv)
      (by simpa [add_assoc,add_comm,add_left_comm] using label w (i+2) hw) huv hvw
  · intro i u v w hu hv hw huv hvw
    exact h.miss_triangle (i+r) u v w (label u i hu)
      (by simpa [add_assoc,add_comm,add_left_comm] using label v (i+1) hv)
      (by simpa [add_assoc,add_comm,add_left_comm] using label w (i+2) hw) huv hvw
  · intro i u v w x hu hv hw hx huw hvx
    exact h.cross_edges (i+r) u v w x (label u i hu)
      (by simpa [add_assoc,add_comm,add_left_comm] using label v (i+1) hv)
      (by simpa [add_assoc,add_comm,add_left_comm] using label w (i+2) hw)
      (by simpa [add_assoc,add_comm,add_left_comm] using label x (i+3) hx) huw hvx

/-- The first conclusion of manuscript Lemma 5.1. -/
theorem reflect (h : FullHeptagram G b) : FullHeptagram G (fun v => -b v) := by
  let b' : V → Fin 7 := fun v => -b v
  have label (v : V) (i : Fin 7) (hi : b' v = i) : b v = -i := by
    exact neg_eq_iff_eq_neg.mp hi
  have linked (i j : Fin 7) (hh : BagsLinked G b (-i) (-j)) : BagsLinked G b' i j := by
    constructor
    · intro u hu
      obtain ⟨v, hv, huv⟩ := hh.1 u (label u i hu)
      exact ⟨v, by simp [b',hv], huv⟩
    · intro v hv
      obtain ⟨u, hu, huv⟩ := hh.2 v (label v j hv)
      exact ⟨u, by simp [b',hu], huv⟩
  change FullHeptagram G b'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨v, hv⟩ := h.bag_surjective (-i)
    exact ⟨v, by simp [b',hv]⟩
  · intro u v huv
    apply h.same_bag_nonadjacent u v
    exact neg_injective huv
  · intro u v huv he
    apply h.opposite_nonadjacent v u _ he.symm
    calc
      b u = -(b' u) := label u (b' u) rfl
      _ = -(b' u + 3) + 3 := by abel
      _ = b v + 3 := by rw [← label v (b' u + 3) huv]
  · intro i
    apply linked
    convert (h.linked_consecutive (-(i+1))).symm using 1 <;> ring
  · intro i
    apply linked
    convert (h.linked_distance_two (-(i+2))).symm using 1 <;> ring
  · intro i u v w hu hv hw huv hvw
    exact (h.close_triangle (-(i+2)) w v u (label w _ hw)
      (by convert label v (i+1) hv using 1 <;> ring)
      (by convert label u i hu using 1 <;> ring) hvw.symm huv.symm).symm
  · intro i u v w hu hv hw huv hvw he
    exact h.miss_triangle (-(i+2)) w v u (label w _ hw)
      (by convert label v (i+1) hv using 1 <;> ring)
      (by convert label u i hu using 1 <;> ring)
      (fun h' => hvw h'.symm) (fun h' => huv h'.symm) he.symm
  · intro i u v w x hu hv hw hx huw hvx
    rcases h.cross_edges (-(i+3)) x w v u (label x _ hx)
      (by convert label w (i+2) hw using 1 <;> ring)
      (by convert label v (i+1) hv using 1 <;> ring)
      (by convert label u i hu using 1 <;> ring) hvx.symm huw.symm with hh | hh
    · exact Or.inr hh.symm
    · exact Or.inl hh.symm

/-- The first conclusion of manuscript Lemma 5.1. -/
theorem complete_two_of_complete_left (h : FullHeptagram G b) (i : Fin 7)
    (hc : BagsComplete G b i (i + 1)) : BagsComplete G b i (i + 2) := by
  intro u w hu hw
  obtain ⟨v, hv, hvw⟩ := (h.linked_consecutive (i + 1)).2 w
    (by simpa [add_assoc] using hw)
  exact h.close_triangle i u v w hu hv hw (hc u v hu hv) hvw

/-- The second conclusion of manuscript Lemma 5.1, with its left endpoint
used as the index. -/
theorem complete_two_of_complete_right (h : FullHeptagram G b) (i : Fin 7)
    (hc : BagsComplete G b (i + 1) (i + 2)) : BagsComplete G b i (i + 2) := by
  intro u w hu hw
  obtain ⟨v, hv, huv⟩ := (h.linked_consecutive i).1 u hu
  exact h.close_triangle i u v w hu hv hw huv (hc v w hv hw)

/-- The axioms used on four consecutive bags.  Keeping the four indices
explicit lets the same argument be applied in either direction. -/
private structure FourBags (G : SimpleGraph V) (b : V → Fin 7)
    (a c d e : Fin 7) : Prop where
  linkedAB : BagsLinked G b a c
  linkedBC : BagsLinked G b c d
  linkedCD : BagsLinked G b d e
  linkedAC : BagsLinked G b a d
  linkedBD : BagsLinked G b c e
  closeABC : ∀ u v w, b u = a → b v = c → b w = d →
    G.Adj u v → G.Adj v w → G.Adj u w
  closeBCD : ∀ u v w, b u = c → b v = d → b w = e →
    G.Adj u v → G.Adj v w → G.Adj u w
  missABC : ∀ u v w, b u = a → b v = c → b w = d →
    ¬ G.Adj u v → ¬ G.Adj v w → ¬ G.Adj u w
  missBCD : ∀ u v w, b u = c → b v = d → b w = e →
    ¬ G.Adj u v → ¬ G.Adj v w → ¬ G.Adj u w
  cross : ∀ u v w x, b u = a → b v = c → b w = d → b x = e →
    G.Adj u w → G.Adj v x → G.Adj u v ∨ G.Adj w x

private theorem FourBags.reverse {a c d e : Fin 7} (h : FourBags G b a c d e) :
    FourBags G b e d c a where
  linkedAB := h.linkedCD.symm
  linkedBC := h.linkedBC.symm
  linkedCD := h.linkedAB.symm
  linkedAC := h.linkedBD.symm
  linkedBD := h.linkedAC.symm
  closeABC := by
    intro u v w hu hv hw huv hvw
    exact (h.closeBCD w v u hw hv hu hvw.symm huv.symm).symm
  closeBCD := by
    intro u v w hu hv hw huv hvw
    exact (h.closeABC w v u hw hv hu hvw.symm huv.symm).symm
  missABC := by
    intro u v w hu hv hw huv hvw huw
    exact h.missBCD w v u hw hv hu (fun h' => hvw h'.symm)
      (fun h' => huv h'.symm) huw.symm
  missBCD := by
    intro u v w hu hv hw huv hvw huw
    exact h.missABC w v u hw hv hu (fun h' => hvw h'.symm)
      (fun h' => huv h'.symm) huw.symm
  cross := by
    intro u v w x hu hv hw hx huw hvx
    rcases h.cross x w v u hx hw hv hu hvx.symm huw.symm with h' | h'
    · exact Or.inr h'.symm
    · exact Or.inl h'.symm

/-- The local assertion in CRST's proof of Lemma 5.2. -/
private theorem FourBags.third_vertex_adjacent {a c d e : Fin 7}
    (h : FourBags G b a c d e) (u w x : V)
    (hu : b u = a) (hw : b w = d) (hx : b x = e) :
    G.Adj u w ∨ G.Adj w x := by
  classical
  by_contra hn
  have huw : ¬ G.Adj u w := fun he => hn (Or.inl he)
  have hwx : ¬ G.Adj w x := fun he => hn (Or.inr he)
  obtain ⟨v, hv, huv⟩ := h.linkedAB.1 u hu
  have hvw : ¬ G.Adj v w := fun he => huw (h.closeABC u v w hu hv hw huv he)
  have hvx : ¬ G.Adj v x := h.missBCD v w x hv hw hx hvw hwx
  obtain ⟨nw, hnw, hvnw⟩ := h.linkedBC.1 v hv
  have hunw : G.Adj u nw := h.closeABC u v nw hu hv hnw huv hvnw
  have hnwx : ¬ G.Adj nw x := fun he => hvx (h.closeBCD v nw x hv hnw hx hvnw he)
  obtain ⟨nv, hnv, hnvx⟩ := h.linkedBD.2 x hx
  have hnvw : G.Adj nv w := by
    by_contra he
    exact h.missBCD nv w x hnv hw hx he hwx hnvx
  have hunv : ¬ G.Adj u nv := fun he => huw (h.closeABC u nv w hu hnv hw he hnvw)
  exact (h.cross u nv nw x hu hnv hnw hx hunw hnvx).elim hunv hnwx

private theorem FourBags.complete_first_or_last {a c d e : Fin 7}
    (h : FourBags G b a c d e) :
    BagsComplete G b a c ∨ BagsComplete G b d e := by
  classical
  by_contra hn
  have hfirst : ¬ BagsComplete G b a c := fun hh => hn (Or.inl hh)
  have hlast : ¬ BagsComplete G b d e := fun hh => hn (Or.inr hh)
  simp only [BagsComplete, not_forall] at hfirst hlast
  obtain ⟨u, v, huv⟩ := hfirst
  obtain ⟨w, x, hwx⟩ := hlast
  obtain ⟨hu, hv, hnuv⟩ := huv
  obtain ⟨hw, hx, hnwx⟩ := hwx
  have huw : G.Adj u w := (h.third_vertex_adjacent u w x hu hw hx).resolve_right hnwx
  have hvx : G.Adj v x := by
    have hh := h.reverse.third_vertex_adjacent x v u hx hv hu
    exact (hh.resolve_right (fun he => hnuv he.symm)).symm
  exact (h.cross u v w x hu hv hw hx huw hvx).elim hnuv hnwx

private theorem fourBags (h : FullHeptagram G b) (i : Fin 7) :
    FourBags G b i (i + 1) (i + 2) (i + 3) where
  linkedAB := h.linked_consecutive i
  linkedBC := by simpa [add_assoc] using h.linked_consecutive (i + 1)
  linkedCD := by simpa [add_assoc] using h.linked_consecutive (i + 2)
  linkedAC := h.linked_distance_two i
  linkedBD := by simpa [add_assoc] using h.linked_distance_two (i + 1)
  closeABC := h.close_triangle i
  closeBCD := by simpa [add_assoc] using h.close_triangle (i + 1)
  missABC := h.miss_triangle i
  missBCD := by simpa [add_assoc] using h.miss_triangle (i + 1)
  cross := h.cross_edges i

/-- Manuscript Lemma 5.2 follows from (S3)--(S6). -/
theorem complete_consecutive_or_two_later (h : FullHeptagram G b) (i : Fin 7) :
    BagsComplete G b i (i + 1) ∨ BagsComplete G b (i + 2) (i + 3) :=
  (h.fourBags i).complete_first_or_last

end FullHeptagram
end TwoP3
