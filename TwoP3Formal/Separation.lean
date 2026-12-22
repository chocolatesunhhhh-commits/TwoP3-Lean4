import Mathlib.Combinatorics.SimpleGraph.Coloring

/-!
# Separations and compatible colorings

Two vertex sets cover a graph and have no edge between their exclusive parts.
Every clique is contained in one of the two sides. Proper colorings of the
induced sides that agree on their overlap glue to a proper coloring of the
whole graph. No finiteness assumption is needed for these two facts.
-/

namespace TwoP3

variable {V : Type*} {C : Type*} {G : SimpleGraph V} {A B : Set V}

/-- There is no edge from the part exclusive to `A` to the part exclusive to `B`. -/
def SeparatedSides (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ ⦃v w : V⦄, v ∈ A → v ∉ B → w ∈ B → w ∉ A → ¬ G.Adj v w

/-- Every edge of a separation is contained in one of its two sides. -/
theorem adjacent_vertices_same_side
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G A B)
    {v w : V} (hvw : G.Adj v w) :
    (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B) := by
  classical
  by_cases hvA : v ∈ A
  · by_cases hwA : w ∈ A
    · exact Or.inl ⟨hvA, hwA⟩
    · have hwB : w ∈ B := (hcover w).resolve_left hwA
      have hvB : v ∈ B := by
        by_contra h
        exact hsep hvA h hwB hwA hvw
      exact Or.inr ⟨hvB, hwB⟩
  · have hvB : v ∈ B := (hcover v).resolve_left hvA
    have hwB : w ∈ B := by
      by_contra h
      have hwA : w ∈ A := (hcover w).resolve_right h
      exact hsep hwA h hvB hvA hvw.symm
    exact Or.inr ⟨hvB, hwB⟩

/-- A clique cannot meet both exclusive parts of a separation. -/
theorem clique_subset_one_side
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G A B)
    {K : Set V} (hK : G.IsClique K) : K ⊆ A ∨ K ⊆ B := by
  classical
  by_cases hKA : K ⊆ A
  · exact Or.inl hKA
  · right
    obtain ⟨x, hxK, hxA⟩ := Set.not_subset.mp hKA
    have hxB : x ∈ B := (hcover x).resolve_left hxA
    intro y hyK
    by_contra hyB
    have hyA : y ∈ A := (hcover y).resolve_right hyB
    have hyx : y ≠ x := by
      intro h
      subst y
      exact hxA hyA
    exact hsep hyA hyB hxB hxA (hK hyK hxK hyx)

/-- Two side colorings are compatible when their colors agree on the overlap. -/
def CompatibleSideColorings
    (cA : (G.induce A).Coloring C) (cB : (G.induce B).Coloring C) : Prop :=
  ∀ (v : V) (hvA : v ∈ A) (hvB : v ∈ B), cA ⟨v, hvA⟩ = cB ⟨v, hvB⟩

/-- Choose the first side's color whenever it is available. -/
noncomputable def glueColors
    (hcover : ∀ v, v ∈ A ∨ v ∈ B)
    (cA : (G.induce A).Coloring C) (cB : (G.induce B).Coloring C) : V → C := by
  classical
  exact fun v => if hvA : v ∈ A then cA ⟨v, hvA⟩
    else cB ⟨v, (hcover v).resolve_left hvA⟩

theorem glueColors_left
    (hcover : ∀ v, v ∈ A ∨ v ∈ B)
    (cA : (G.induce A).Coloring C) (cB : (G.induce B).Coloring C)
    {v : V} (hvA : v ∈ A) : glueColors hcover cA cB v = cA ⟨v, hvA⟩ := by
  classical
  simp [glueColors, hvA]

theorem glueColors_right
    (hcover : ∀ v, v ∈ A ∨ v ∈ B)
    (cA : (G.induce A).Coloring C) (cB : (G.induce B).Coloring C)
    (hcompat : CompatibleSideColorings cA cB)
    {v : V} (hvB : v ∈ B) : glueColors hcover cA cB v = cB ⟨v, hvB⟩ := by
  classical
  by_cases hvA : v ∈ A
  · simpa [glueColors, hvA] using hcompat v hvA hvB
  · simp [glueColors, hvA]

/-- Compatible proper colorings of a separation glue to a proper coloring. -/
noncomputable def glueColoring
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G A B)
    (cA : (G.induce A).Coloring C) (cB : (G.induce B).Coloring C)
    (hcompat : CompatibleSideColorings cA cB) : G.Coloring C := by
  refine SimpleGraph.Coloring.mk (glueColors hcover cA cB) ?_
  intro v w hvw
  rcases adjacent_vertices_same_side hcover hsep hvw with hA | hB
  · rw [glueColors_left hcover cA cB hA.1, glueColors_left hcover cA cB hA.2]
    exact cA.valid hvw
  · rw [glueColors_right hcover cA cB hcompat hB.1,
      glueColors_right hcover cA cB hcompat hB.2]
    exact cB.valid hvw

/-- The gluing construction preserves the number of available colors. -/
theorem colorable_of_compatible_side_colorings
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G A B) {k : ℕ}
    (cA : (G.induce A).Coloring (Fin k)) (cB : (G.induce B).Coloring (Fin k))
    (hcompat : CompatibleSideColorings cA cB) : G.Colorable k :=
  ⟨glueColoring hcover hsep cA cB hcompat⟩

/-- Restrict a proper coloring to an induced subgraph without changing its palette. -/
def restrictColoring (c : G.Coloring C) (A : Set V) : (G.induce A).Coloring C :=
  c.comp (SimpleGraph.Embedding.induce A).toHom

/-- Restrictions of the same coloring automatically agree on an overlap. -/
theorem restrictedColorings_compatible (c : G.Coloring C) :
    CompatibleSideColorings (restrictColoring c A) (restrictColoring c B) := by
  intro v hvA hvB
  rfl

/-- The common palette used in the chromatic maximum criterion. -/
noncomputable def separationPaletteSize (G : SimpleGraph V) (A B : Set V) : ℕ :=
  max (G.induce A).chromaticNumber.toNat (G.induce B).chromaticNumber.toNat

/-- On a finite vertex type the chromatic number is a finite extended natural. -/
theorem finite_chromaticNumber_ne_top (G : SimpleGraph V) [Finite V] :
    G.chromaticNumber ≠ ⊤ :=
  SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
    ⟨_, G.colorable_chromaticNumber_of_fintype⟩

theorem separationPaletteSize_coe [Finite V] :
    (separationPaletteSize G A B : ℕ∞) =
      max (G.induce A).chromaticNumber (G.induce B).chromaticNumber := by
  have hcast : (separationPaletteSize G A B : ℕ∞) =
      max ((G.induce A).chromaticNumber.toNat : ℕ∞)
        ((G.induce B).chromaticNumber.toNat : ℕ∞) := by
    simpa only [separationPaletteSize, ENat.some_eq_coe] using
      (WithTop.coe_max (G.induce A).chromaticNumber.toNat
        (G.induce B).chromaticNumber.toNat)
  rw [hcast]
  rw [ENat.coe_toNat (finite_chromaticNumber_ne_top (G.induce A)),
    ENat.coe_toNat (finite_chromaticNumber_ne_top (G.induce B))]

/-- A compatible pair using the larger side chromatic number realizes the
chromatic maximum equality for the whole separation. -/
theorem chromaticNumber_eq_max_of_compatible_side_colorings [Finite V]
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G A B)
    (cA : (G.induce A).Coloring (Fin (separationPaletteSize G A B)))
    (cB : (G.induce B).Coloring (Fin (separationPaletteSize G A B)))
    (hcompat : CompatibleSideColorings cA cB) :
    G.chromaticNumber =
      max (G.induce A).chromaticNumber (G.induce B).chromaticNumber := by
  apply le_antisymm
  · have h := (colorable_of_compatible_side_colorings hcover hsep cA cB hcompat).chromaticNumber_le
    rwa [separationPaletteSize_coe] at h
  · exact max_le
      (SimpleGraph.chromaticNumber_mono_of_embedding (SimpleGraph.Embedding.induce A))
      (SimpleGraph.chromaticNumber_mono_of_embedding (SimpleGraph.Embedding.induce B))

/-- The chromatic maximum equality holds precisely when optimal-size side
colorings can be made to agree on their overlap. The forward implication
restricts one global coloring with the optimal palette; the reverse implication
uses `glueColoring`. This includes empty sides and the zero-color case. -/
theorem chromaticNumber_eq_max_iff_compatible_side_colorings [Finite V]
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G A B) :
    G.chromaticNumber =
        max (G.induce A).chromaticNumber (G.induce B).chromaticNumber ↔
      ∃ (cA : (G.induce A).Coloring (Fin (separationPaletteSize G A B)))
        (cB : (G.induce B).Coloring (Fin (separationPaletteSize G A B))),
        CompatibleSideColorings cA cB := by
  constructor
  · intro heq
    have hcolor : G.Colorable (separationPaletteSize G A B) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp (by
        rw [separationPaletteSize_coe]
        exact heq.le)
    obtain ⟨c⟩ := hcolor
    exact ⟨restrictColoring c A, restrictColoring c B, restrictedColorings_compatible c⟩
  · rintro ⟨cA, cB, hcompat⟩
    exact chromaticNumber_eq_max_of_compatible_side_colorings hcover hsep cA cB hcompat

/-- The same criterion stated with ordinary natural-valued chromatic numbers. -/
theorem chromaticNumber_toNat_eq_max_iff_compatible_side_colorings [Finite V]
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G A B) :
    G.chromaticNumber.toNat =
        max (G.induce A).chromaticNumber.toNat (G.induce B).chromaticNumber.toNat ↔
      ∃ (cA : (G.induce A).Coloring (Fin (separationPaletteSize G A B)))
        (cB : (G.induce B).Coloring (Fin (separationPaletteSize G A B))),
        CompatibleSideColorings cA cB := by
  rw [← chromaticNumber_eq_max_iff_compatible_side_colorings hcover hsep]
  rw [← separationPaletteSize_coe,
    ← ENat.coe_toNat (finite_chromaticNumber_ne_top G), ENat.coe_inj]
  rfl

end TwoP3
