import TwoP3Formal.Blowups

/-!
# The normalized seven-bag core

This module formalizes the coloring and clique assertions for the seven-bag
core in manuscript Definition 3.2, with all `Y` sets empty. Bag labels here are
zero-based: `0` denotes `W_1`, and `6` denotes `W_7`.

`NormalizedHeptagramCore` records the stable bags, the distance-three nonedges,
the complete pairs in conditions (2)--(3), the three consecutive linked pairs,
and the triangle implication in condition (4). The additional linkedness of
`W_1,W_3` and condition (5) are not needed for these conclusions and are omitted.

**Scope:** the normalization theorem deriving this labeling from the heptagram
axioms (S1)--(S6), namely manuscript Lemma 5.3, is NOT proved in this module.
-/

namespace TwoP3

open SimpleGraph

/-- All allowed pairs in a seven-bag core, completed to edges. -/
def heptaPattern : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ j ≠ i + 3 ∧ i ≠ j + 3
  symm := by
    intro i j h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := by
    intro i h
    exact h.1 rfl

instance : DecidableRel heptaPattern.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ j ≠ i + 3 ∧ i ≠ j + 3))

/-- Multiplication by two converts the bag order into the standard antihole order. -/
def heptaPatternToAntiC7 : heptaPattern ↪g antiC7 where
  toFun := fun i => 2 * i
  inj' := by decide
  map_rel_iff' := by decide

/-- The inverse relabeling multiplies the standard antihole index by four. -/
def antiC7ToHeptaPattern : antiC7 ↪g heptaPattern where
  toFun := fun i => 4 * i
  inj' := by decide
  map_rel_iff' := by decide

theorem heptaPattern_clique_number : heptaPattern.cliqueNum = 3 := by
  apply Nat.le_antisymm
  · simpa [antiC7_clique_number] using cliqueNum_le_of_hom heptaPatternToAntiC7.toHom
  · simpa [antiC7_clique_number] using cliqueNum_le_of_hom antiC7ToHeptaPattern.toHom

theorem heptaPattern_chromatic_number : heptaPattern.chromaticNumber = 4 := by
  apply le_antisymm
  · simpa [antiC7_chromatic_number] using
      chromaticNumber_mono_of_embedding heptaPatternToAntiC7
  · simpa [antiC7_chromatic_number] using
      chromaticNumber_mono_of_embedding antiC7ToHeptaPattern

variable {V : Type*}

/-- Two labeled bags are complete to each other. -/
def BagsComplete (G : SimpleGraph V) (b : V → Fin 7) (i j : Fin 7) : Prop :=
  ∀ u v, b u = i → b v = j → G.Adj u v

/-- Every vertex in each bag has a neighbor in the other bag. -/
def BagsLinked (G : SimpleGraph V) (b : V → Fin 7) (i j : Fin 7) : Prop :=
  (∀ u, b u = i → ∃ v, b v = j ∧ G.Adj u v) ∧
  (∀ v, b v = j → ∃ u, b u = i ∧ G.Adj u v)

/-- The conditions of Definition 3.2 actually needed for the seven-bag bounds.
Surjectivity means that each of the seven bags is nonempty. -/
structure NormalizedHeptagramCore (G : SimpleGraph V) (b : V → Fin 7) : Prop where
  bag_surjective : Function.Surjective b
  same_bag_nonadjacent : ∀ u v, b u = b v → ¬ G.Adj u v
  opposite_nonadjacent : ∀ u v, b v = b u + 3 → ¬ G.Adj u v
  distance_two_complete : ∀ i : Fin 7, i ≠ 0 → BagsComplete G b i (i + 2)
  consecutive_complete : ∀ i : Fin 7,
    (i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6) → BagsComplete G b i (i + 1)
  linked01 : BagsLinked G b 0 1
  linked12 : BagsLinked G b 1 2
  linked45 : BagsLinked G b 4 5
  close_triangle : ∀ u v w, b u = 0 → b v = 1 → b w = 2 →
    G.Adj u v → G.Adj v w → G.Adj u w

namespace NormalizedHeptagramCore

variable {G : SimpleGraph V} {b : V → Fin 7}

/-- Every edge of the core lies in an allowed pair of bags. -/
def labelHom (h : NormalizedHeptagramCore G b) : G →g heptaPattern where
  toFun := b
  map_rel' := by
    intro u v huv
    refine ⟨?_, ?_, ?_⟩
    · exact fun heq => h.same_bag_nonadjacent u v heq huv
    · exact fun heq => h.opposite_nonadjacent u v heq huv
    · exact fun heq => h.opposite_nonadjacent v u heq huv.symm

/-- Choose seven representatives inducing the completed seven-bag pattern. -/
theorem pattern_embeds (h : NormalizedHeptagramCore G b) : Nonempty (heptaPattern ↪g G) := by
  classical
  obtain ⟨w2, hw2⟩ := h.bag_surjective 1
  obtain ⟨w1, hw1, h12⟩ := h.linked01.2 w2 hw2
  obtain ⟨w3, hw3, h23⟩ := h.linked12.1 w2 hw2
  obtain ⟨w4, hw4⟩ := h.bag_surjective 3
  obtain ⟨w5, hw5⟩ := h.bag_surjective 4
  obtain ⟨w6, hw6, h56⟩ := h.linked45.1 w5 hw5
  obtain ⟨w7, hw7⟩ := h.bag_surjective 6
  let r : Fin 7 → V := ![w1, w2, w3, w4, w5, w6, w7]
  have hr : ∀ i, b (r i) = i := by
    intro i
    fin_cases i <;> simp [r, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  have h01 : G.Adj (r 0) (r 1) := h12
  have h12' : G.Adj (r 1) (r 2) := h23
  have h02 : G.Adj (r 0) (r 2) := h.close_triangle _ _ _ hw1 hw2 hw3 h12 h23
  have h45 : G.Adj (r 4) (r 5) := h56
  have hd (i : Fin 7) (hi : i ≠ 0) : G.Adj (r i) (r (i + 2)) :=
    h.distance_two_complete i hi _ _ (hr i) (hr (i + 2))
  have hc (i : Fin 7) (hi : i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6) :
      G.Adj (r i) (r (i + 1)) :=
    h.consecutive_complete i hi _ _ (hr i) (hr (i + 1))
  have h13 := hd 1 (by decide)
  have h24 := hd 2 (by decide)
  have h35 := hd 3 (by decide)
  have h46 := hd 4 (by decide)
  have h50 := hd 5 (by decide)
  have h61 := hd 6 (by decide)
  have h23' := hc 2 (by decide)
  have h34 := hc 3 (by decide)
  have h56' := hc 5 (by decide)
  have h60 := hc 6 (by decide)
  have hadj : ∀ i j, heptaPattern.Adj i j → G.Adj (r i) (r j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exfalso; revert hij; decide
      | exact h01 | exact h01.symm
      | exact h12' | exact h12'.symm
      | exact h02 | exact h02.symm
      | exact h45 | exact h45.symm
      | exact h13 | exact h13.symm
      | exact h24 | exact h24.symm
      | exact h35 | exact h35.symm
      | exact h46 | exact h46.symm
      | exact h50 | exact h50.symm
      | exact h61 | exact h61.symm
      | exact h23' | exact h23'.symm
      | exact h34 | exact h34.symm
      | exact h56' | exact h56'.symm
      | exact h60 | exact h60.symm
  refine ⟨{
    toFun := r
    inj' := Function.LeftInverse.injective hr
    map_rel_iff' := ?_ }⟩
  intro i j
  constructor
  · intro hij
    have he := h.labelHom.map_rel hij
    change heptaPattern.Adj (b (r i)) (b (r j)) at he
    simpa only [hr i, hr j] using he
  · exact hadj i j

/-- Every normalized seven-bag core contains an induced seven-antihole. -/
noncomputable def antiC7Embedding (h : NormalizedHeptagramCore G b) : antiC7 ↪g G :=
  (Classical.choice h.pattern_embeds).comp antiC7ToHeptaPattern

theorem chromatic_number (h : NormalizedHeptagramCore G b) : G.chromaticNumber = 4 := by
  apply le_antisymm
  · have hle : G.chromaticNumber ≤ heptaPattern.chromaticNumber := by
      apply chromaticNumber_le_of_forall_imp
      intro n hn
      obtain ⟨f⟩ := hn
      exact ⟨f.comp h.labelHom⟩
    simpa [heptaPattern_chromatic_number] using hle
  · simpa [antiC7_chromatic_number] using chromaticNumber_mono_of_embedding h.antiC7Embedding

theorem clique_number [Finite V] (h : NormalizedHeptagramCore G b) : G.cliqueNum = 3 := by
  apply Nat.le_antisymm
  · simpa [heptaPattern_clique_number] using cliqueNum_le_of_hom h.labelHom
  · simpa [antiC7_clique_number] using cliqueNum_le_of_hom h.antiC7Embedding.toHom

end NormalizedHeptagramCore
end TwoP3
