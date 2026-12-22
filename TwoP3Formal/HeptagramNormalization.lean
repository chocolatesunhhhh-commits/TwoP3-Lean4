import TwoP3Formal.HeptagramAxioms

/-!
# Normalizing an arbitrary heptagram

This module proves that every core satisfying the full axioms (S1)--(S6)
has the normalized cyclic labeling used in `Heptagram.lean`.  The finite
index argument enumerates only the 128 possible patterns of complete
consecutive bag pairs; `decide` produces a proof checked by Lean's kernel.
No imported graph-theoretic result is assumed.
-/

namespace TwoP3

open SimpleGraph

private theorem seven_index_pattern :
    ∀ c : Fin 7 → Bool,
      (∀ i, c i = true ∨ c (i + 2) = true) →
      ∃ r : Fin 7,
        (∀ i, i ≠ 0 → c (i + r) = true ∨ c (i + 1 + r) = true) ∧
        (∀ i, (i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6) → c (i + r) = true) := by
  decide +kernel

namespace FullHeptagram

variable {V : Type*} {G : SimpleGraph V} {b : V → Fin 7}

/-- The exceptional-index form of manuscript Lemma 5.3. -/
theorem exceptional_index (h : FullHeptagram G b) :
    ∃ e : Fin 7,
      (∀ j, j ≠ e → BagsComplete G b (j - 1) (j + 1)) ∧
      (∀ j, (j = e - 3 ∨ j = e - 2 ∨ j = e + 1 ∨ j = e + 2) →
        BagsComplete G b j (j + 1)) := by
  classical
  let c : Fin 7 → Bool := fun i => decide (BagsComplete G b i (i + 1))
  have hc : ∀ i, c i = true ∨ c (i + 2) = true := by
    intro i
    rcases h.complete_consecutive_or_two_later i with hi | hi
    · exact Or.inl (by simpa [c] using hi)
    · exact Or.inr (by simpa [c, add_assoc] using hi)
  obtain ⟨r, hr_two, hr_one⟩ := seven_index_pattern c hc
  refine ⟨r + 1, ?_, ?_⟩
  · intro j hj
    have hi : j - 1 - r ≠ 0 := by
      intro he
      exact hj (sub_eq_iff_eq_add.mp (sub_eq_zero.mp he))
    have hh := hr_two (j - 1 - r) hi
    have h1 : j - 1 - r + r = j - 1 := by ring
    have h2 : j - 1 - r + 1 + r = j := by ring
    rw [h1, h2] at hh
    rcases hh with hleft | hright
    · have hl : BagsComplete G b (j - 1) (j - 1 + 1) := by simpa [c] using hleft
      have he : j - 1 + 2 = j + 1 := by ring
      simpa only [he] using h.complete_two_of_complete_left (j - 1) hl
    · have hr : BagsComplete G b j (j + 1) := by simpa [c] using hright
      have he1 : j - 1 + 1 = j := by ring
      have he2 : j - 1 + 2 = j + 1 := by ring
      have hr' : BagsComplete G b (j - 1 + 1) (j - 1 + 2) := by
        simpa only [he1, he2] using hr
      simpa only [he2] using h.complete_two_of_complete_right (j - 1) hr'
  · intro j hj
    have hi : j - r = 2 ∨ j - r = 3 ∨ j - r = 5 ∨ j - r = 6 := by
      revert hj
      fin_cases r <;> fin_cases j <;> decide
    have hh := hr_one (j - r) hi
    simpa [c] using hh

/-- Pairs at cyclic distance one or two are linked by (S3). -/
theorem linked_of_near (h : FullHeptagram G b) (i j : Fin 7)
    (hij : j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2) :
    BagsLinked G b i j := by
  rcases hij with hij | hij | hij | hij
  · simpa only [hij] using h.linked_consecutive i
  · simpa only [hij] using h.linked_distance_two i
  · simpa only [hij] using (h.linked_consecutive j).symm
  · simpa only [hij] using (h.linked_distance_two j).symm

/-- Bag pairs forced to be complete for a specified exceptional index. -/
def ForcedComplete (e i j : Fin 7) : Prop :=
  (j = i + 2 ∧ i + 1 ≠ e) ∨ (i = j + 2 ∧ j + 1 ≠ e) ∨
  (j = i + 1 ∧ (i = e - 3 ∨ i = e - 2 ∨ i = e + 1 ∨ i = e + 2)) ∨
  (i = j + 1 ∧ (j = e - 3 ∨ j = e - 2 ∨ j = e + 1 ∨ j = e + 2))

instance (e i j : Fin 7) : Decidable (ForcedComplete e i j) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)))

theorem forced_complete {e : Fin 7}
    (hd : ∀ j, j ≠ e → BagsComplete G b (j - 1) (j + 1))
    (hc : ∀ j, (j = e - 3 ∨ j = e - 2 ∨ j = e + 1 ∨ j = e + 2) →
      BagsComplete G b j (j + 1))
    {i j : Fin 7} (hf : ForcedComplete e i j) : BagsComplete G b i j := by
  have hd' (a : Fin 7) (ha : a + 1 ≠ e) : BagsComplete G b a (a + 2) := by
    have hh := hd (a + 1) ha
    simpa [add_assoc] using hh
  rcases hf with ⟨hij, he⟩ | ⟨hij, he⟩ | ⟨hij, he⟩ | ⟨hij, he⟩
  · simpa only [hij] using hd' i he
  · simpa only [hij] using (hd' j he).symm
  · simpa only [hij] using hc i he
  · simpa only [hij] using (hc j he).symm

/-- Transfer completeness using the complete-pair alternatives of Lemma 5.3. -/
theorem complete_transfer (h : FullHeptagram G b) (i j k l : Fin 7)
    (hij : ¬BagsComplete G b i j)
    (hp : ∀ e, ForcedComplete e i j ∨ ForcedComplete e k l) : BagsComplete G b k l := by
  obtain ⟨e, hd, hc⟩ := h.exceptional_index
  rcases hp e with he | he
  · exact (hij (forced_complete hd hc he)).elim
  · exact forced_complete hd hc he

private theorem common_neighbor_index_cases :
    ∀ e i t : Fin 7, (t = i - 3 ∨ t = i ∨ t = i + 3) →
      (ForcedComplete e (i - 2) t ∨ ForcedComplete e (i + 2) t) ∧
      (t = (i - 2) + 1 ∨ t = (i - 2) + 2 ∨ (i - 2) = t + 1 ∨ (i - 2) = t + 2) ∧
      (t = (i + 2) + 1 ∨ t = (i + 2) + 2 ∨ (i + 2) = t + 1 ∨ (i + 2) = t + 2) := by
  decide +kernel

/-- Manuscript Lemma 5.3(i), including all three common-neighbor bags. -/
theorem common_neighbor (h : FullHeptagram G b) (i t : Fin 7)
    (ht : t = i - 3 ∨ t = i ∨ t = i + 3)
    (u v : V) (hu : b u = i - 2) (hv : b v = i + 2) :
    ∃ w, b w = t ∧ G.Adj u w ∧ G.Adj v w := by
  obtain ⟨e, hd, hc⟩ := h.exceptional_index
  obtain ⟨hforced, hnear_u, hnear_v⟩ := common_neighbor_index_cases e i t ht
  rcases hforced with hf | hf
  · obtain ⟨w, hw, hvw⟩ := (h.linked_of_near (i + 2) t hnear_v).1 v hv
    exact ⟨w, hw, forced_complete hd hc hf u w hu hw, hvw⟩
  · obtain ⟨w, hw, huw⟩ := (h.linked_of_near (i - 2) t hnear_u).1 u hu
    exact ⟨w, hw, huw, forced_complete hd hc hf v w hv hw⟩

/-- Manuscript Lemma 5.3(ii).  The three edges have the requested bag order;
the nonconsecutive pairs are nonedges by (S2). -/
theorem three_edge_path (h : FullHeptagram G b) (i : Fin 7)
    (u v : V) (hu : b u = i - 2) (hv : b v = i + 2) :
    ∃ a c, b a = i - 1 ∧ b c = i + 1 ∧ G.Adj u a ∧ G.Adj a c ∧ G.Adj c v := by
  obtain ⟨e, hd, hc⟩ := h.exceptional_index
  by_cases hi : i = e
  · subst e
    obtain ⟨a, ha⟩ := h.bag_surjective (i - 1)
    obtain ⟨c, hc', hac⟩ := (h.linked_distance_two (i - 1)).1 a ha
    have he1 : i - 1 + 2 = i + 1 := by ring
    rw [he1] at hc'
    have hleft := hc (i - 2) (Or.inr (Or.inl rfl))
    have hright := hc (i + 1) (Or.inr (Or.inr (Or.inl rfl)))
    have he2 : i - 2 + 1 = i - 1 := by ring
    have he3 : i + 1 + 1 = i + 2 := by ring
    refine ⟨a, c, ha, hc', ?_, hac, ?_⟩
    · exact hleft u a hu (by simpa only [he2] using ha)
    · exact hright c v hc' (by simpa only [he3] using hv)
  · obtain ⟨a, ha, hua⟩ := (h.linked_consecutive (i - 2)).1 u hu
    obtain ⟨c, hc', hcv⟩ := (h.linked_consecutive (i + 1)).2 v
      (by simpa [add_assoc] using hv)
    have he : i - 2 + 1 = i - 1 := by ring
    rw [he] at ha
    exact ⟨a, c, ha, hc', hua, hd i hi a c ha hc', hcv⟩

/-- Manuscript Lemma 5.3's normalization conclusion.  Subtracting `r` is a
cyclic relabeling of the bags, with no change to the graph or its vertices. -/
theorem exists_normalized_rotation (h : FullHeptagram G b) :
    ∃ r : Fin 7, NormalizedHeptagramCore G (fun v => b v - r) := by
  classical
  let c : Fin 7 → Bool := fun i => decide (BagsComplete G b i (i + 1))
  have hc : ∀ i, c i = true ∨ c (i + 2) = true := by
    intro i
    rcases h.complete_consecutive_or_two_later i with hi | hi
    · exact Or.inl (by simpa [c] using hi)
    · exact Or.inr (by simpa [c, add_assoc] using hi)
  obtain ⟨r, hr_two, hr_one⟩ := seven_index_pattern c hc
  let b' : V → Fin 7 := fun v => b v - r
  have label (v : V) (i : Fin 7) (hi : b' v = i) : b v = i + r := by
    exact sub_eq_iff_eq_add.mp hi
  have complete (i j : Fin 7) (hh : BagsComplete G b (i + r) (j + r)) :
      BagsComplete G b' i j := by
    intro u v hu hv
    exact hh u v (label u i hu) (label v j hv)
  refine ⟨r, ?_⟩
  change NormalizedHeptagramCore G b'
  refine {
    bag_surjective := ?_
    same_bag_nonadjacent := ?_
    opposite_nonadjacent := ?_
    distance_two_complete := ?_
    consecutive_complete := ?_
    linked01 := ?_
    linked12 := ?_
    linked45 := ?_
    close_triangle := ?_ }
  · intro i
    obtain ⟨v, hv⟩ := h.bag_surjective (i + r)
    exact ⟨v, by simp [b', hv]⟩
  · intro u v huv
    apply h.same_bag_nonadjacent u v
    exact (label u (b' v) huv).trans (label v (b' v) rfl).symm
  · intro u v huv
    apply h.opposite_nonadjacent u v
    calc
      b v = (b' u + 3) + r := label v (b' u + 3) huv
      _ = (b' u + r) + 3 := by abel
      _ = b u + 3 := by rw [← label u (b' u) rfl]
  · intro i hi
    apply complete
    rcases hr_two i hi with hleft | hright
    · have hl : BagsComplete G b (i + r) ((i + r) + 1) := by
        simpa [c] using hleft
      simpa [add_assoc, add_comm, add_left_comm] using
        h.complete_two_of_complete_left (i + r) hl
    · have hh : BagsComplete G b ((i + r) + 1) ((i + r) + 2) := by
        simpa [c, add_assoc, add_comm, add_left_comm] using hright
      simpa [add_assoc, add_comm, add_left_comm] using
        h.complete_two_of_complete_right (i + r) hh
  · intro i hi
    apply complete
    have hh := hr_one i hi
    simpa [c, add_assoc, add_comm, add_left_comm] using hh
  · constructor
    · intro u hu
      obtain ⟨v, hv, huv⟩ := (h.linked_consecutive r).1 u
        (by simpa using label u 0 hu)
      refine ⟨v, ?_, huv⟩
      change b v - r = 1
      rw [hv]
      abel
    · intro v hv
      obtain ⟨u, hu, huv⟩ := (h.linked_consecutive r).2 v
        (by simpa [add_comm] using label v 1 hv)
      exact ⟨u, by simp [b', hu], huv⟩
  · constructor
    · intro u hu
      obtain ⟨v, hv, huv⟩ := (h.linked_consecutive (1 + r)).1 u (label u 1 hu)
      refine ⟨v, ?_, huv⟩
      change b v - r = 2
      rw [hv]
      abel
    · intro v hv
      obtain ⟨u, hu, huv⟩ := (h.linked_consecutive (1 + r)).2 v
        (by simpa [add_assoc, add_comm, add_left_comm] using label v 2 hv)
      refine ⟨u, ?_, huv⟩
      change b u - r = 1
      rw [hu]
      abel
  · constructor
    · intro u hu
      obtain ⟨v, hv, huv⟩ := (h.linked_consecutive (4 + r)).1 u (label u 4 hu)
      refine ⟨v, ?_, huv⟩
      change b v - r = 5
      rw [hv]
      abel
    · intro v hv
      obtain ⟨u, hu, huv⟩ := (h.linked_consecutive (4 + r)).2 v
        (by simpa [add_assoc, add_comm, add_left_comm] using label v 5 hv)
      refine ⟨u, ?_, huv⟩
      change b u - r = 4
      rw [hu]
      abel
  · intro u v w hu hv hw huv hvw
    exact h.close_triangle r u v w (by simpa using label u 0 hu)
      (by simpa [add_comm] using label v 1 hv)
      (by simpa [add_comm] using label w 2 hw) huv hvw

/-- Every heptagram, without any assumed normalization, contains a seven-antihole. -/
noncomputable def antiC7Embedding (h : FullHeptagram G b) : antiC7 ↪g G :=
  (Classical.choose_spec h.exists_normalized_rotation).antiC7Embedding

theorem chromatic_number (h : FullHeptagram G b) : G.chromaticNumber = 4 := by
  obtain ⟨r, hr⟩ := h.exists_normalized_rotation
  exact hr.chromatic_number

theorem clique_number [Finite V] (h : FullHeptagram G b) : G.cliqueNum = 3 := by
  obtain ⟨r, hr⟩ := h.exists_normalized_rotation
  exact hr.clique_number

end FullHeptagram

/-- The pairs that are complete in the normalized labeling. -/
def NormalizedCompletePair (i j : Fin 7) : Prop :=
  (j = i + 2 ∧ i ≠ 0) ∨ (i = j + 2 ∧ j ≠ 0) ∨
  (j = i + 1 ∧ (i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6)) ∨
  (i = j + 1 ∧ (j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6))

instance (i j : Fin 7) : Decidable (NormalizedCompletePair i j) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)))

namespace NormalizedHeptagramCore
variable {V : Type*} {G : SimpleGraph V} {b : V → Fin 7}

theorem forced_adjacent (h : NormalizedHeptagramCore G b) (u v : V)
    (hf : NormalizedCompletePair (b u) (b v)) : G.Adj u v := by
  rcases hf with ⟨hij, he⟩ | ⟨hij, he⟩ | ⟨hij, he⟩ | ⟨hij, he⟩
  · exact h.distance_two_complete (b u) he u v rfl hij
  · exact (h.distance_two_complete (b v) he v u rfl hij).symm
  · exact h.consecutive_complete (b u) he u v rfl hij
  · exact (h.consecutive_complete (b v) he v u rfl hij).symm

end NormalizedHeptagramCore
end TwoP3
