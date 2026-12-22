import TwoP3Formal.Kempe
import TwoP3Formal.Compliance

/-! Extending one fixed core coloring over actual components of its complement. -/
namespace TwoP3
open SimpleGraph
variable {V C : Type*} {G : SimpleGraph V}

abbrev OutsideComponent (G : SimpleGraph V) (W : Set V) :=
  (G.induce Wᶜ).ConnectedComponent

def outsidePart (G : SimpleGraph V) (W : Set V) (c : OutsideComponent G W) : Set V :=
  {v | ∃ hv : v ∉ W, (G.induce Wᶜ).connectedComponentMk ⟨v, hv⟩ = c}

theorem outsidePart_not_mem_core {W : Set V} {c : OutsideComponent G W}
    {v : V} (hv : v ∈ outsidePart G W c) : v ∉ W := hv.choose

theorem outsidePart_of_not_mem {W : Set V} {v : V} (hv : v ∉ W) :
    v ∈ outsidePart G W ((G.induce Wᶜ).connectedComponentMk ⟨v, hv⟩) :=
  ⟨hv, rfl⟩

theorem outsidePart_nonempty (W : Set V) (c : OutsideComponent G W) :
    (outsidePart G W c).Nonempty := by
  obtain ⟨v, hv⟩ := c.nonempty_supp
  exact ⟨v.val, v.property, hv⟩

theorem outsidePart_index_unique {W : Set V} {c d : OutsideComponent G W}
    {v : V} (hc : v ∈ outsidePart G W c) (hd : v ∈ outsidePart G W d) : c = d := by
  obtain ⟨hv, hc⟩ := hc
  obtain ⟨_, hd⟩ := hd
  exact hc.symm.trans hd

theorem outsidePart_adj_same {W : Set V} {c d : OutsideComponent G W}
    {v w : V} (hv : v ∈ outsidePart G W c) (hw : w ∈ outsidePart G W d)
    (hvw : G.Adj v w) : c = d := by
  obtain ⟨hv, hc⟩ := hv
  obtain ⟨hw, hd⟩ := hw
  exact hc.symm.trans ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    (show (G.induce Wᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw)).trans hd)

/-- The external open neighborhood of a vertex set. -/
def externalNeighborhood (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | v ∉ S ∧ ∃ u ∈ S, G.Adj v u}

theorem outsidePart_neighbors_subset_core (W : Set V) (c : OutsideComponent G W) :
    externalNeighborhood G (outsidePart G W c) ⊆ W := by
  intro v hv
  obtain ⟨hnot, u, hu, hvu⟩ := hv
  by_contra hvW
  have hh := outsidePart_adj_same (outsidePart_of_not_mem hvW) hu hvu
  exact hnot ⟨hvW, hh⟩

def corePiece (G : SimpleGraph V) (W : Set V) (c : OutsideComponent G W) : Set V :=
  W ∪ outsidePart G W c

noncomputable def colorsOnComponents (W : Set V) (g : (G.induce W).Coloring C)
    (f : ∀ c : OutsideComponent G W, (G.induce (corePiece G W c)).Coloring C) : V → C := by
  classical
  exact fun v => if hv : v ∈ W then g ⟨v, hv⟩ else
    f ((G.induce Wᶜ).connectedComponentMk ⟨v, hv⟩)
      ⟨v, Or.inr (outsidePart_of_not_mem hv)⟩

theorem colorsOnComponents_core (W : Set V) (g : (G.induce W).Coloring C)
    (f : ∀ c : OutsideComponent G W, (G.induce (corePiece G W c)).Coloring C)
    {v : V} (hv : v ∈ W) : colorsOnComponents W g f v = g ⟨v, hv⟩ := by
  classical
  simp [colorsOnComponents, hv]

theorem colorsOnComponents_piece (W : Set V) (g : (G.induce W).Coloring C)
    (f : ∀ c : OutsideComponent G W, (G.induce (corePiece G W c)).Coloring C)
    (hfix : ∀ c v (hv : v ∈ W), f c ⟨v, Or.inl hv⟩ = g ⟨v, hv⟩)
    (c : OutsideComponent G W) {v : V} (hv : v ∈ corePiece G W c) :
    colorsOnComponents W g f v = f c ⟨v, hv⟩ := by
  classical
  by_cases hvW : v ∈ W
  · exact (colorsOnComponents_core W g f hvW).trans (hfix c v hvW).symm
  · obtain ⟨_, hc⟩ := hv.resolve_left hvW
    simp only [colorsOnComponents, hvW, dite_false]
    subst c
    rfl

/-- Arbitrarily many component extensions that agree with the same core
coloring glue to one proper coloring. This uses actual connected components. -/
noncomputable def glueComponentColorings (W : Set V) (g : (G.induce W).Coloring C)
    (f : ∀ c : OutsideComponent G W, (G.induce (corePiece G W c)).Coloring C)
    (hfix : ∀ c v (hv : v ∈ W), f c ⟨v, Or.inl hv⟩ = g ⟨v, hv⟩) :
    G.Coloring C := by
  classical
  refine SimpleGraph.Coloring.mk (colorsOnComponents W g f) ?_
  intro v w hvw
  by_cases hvW : v ∈ W
  · by_cases hwW : w ∈ W
    · rw [colorsOnComponents_core W g f hvW, colorsOnComponents_core W g f hwW]
      exact g.valid hvw
    · let c := (G.induce Wᶜ).connectedComponentMk ⟨w, hwW⟩
      rw [colorsOnComponents_piece W g f hfix c (Or.inl hvW),
        colorsOnComponents_piece W g f hfix c (Or.inr (outsidePart_of_not_mem hwW))]
      exact (f c).valid hvw
  · let c := (G.induce Wᶜ).connectedComponentMk ⟨v, hvW⟩
    have hwC : w ∈ corePiece G W c := by
      by_cases hwW : w ∈ W
      · exact Or.inl hwW
      · right
        exact ⟨hwW, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (show (G.induce Wᶜ).Adj ⟨v, hvW⟩ ⟨w, hwW⟩ from hvw)).symm⟩
    rw [colorsOnComponents_piece W g f hfix c (Or.inr (outsidePart_of_not_mem hvW)),
      colorsOnComponents_piece W g f hfix c hwC]
    exact (f c).valid hvw

def componentClosedSet (G : SimpleGraph V) (W : Set V)
    (c : OutsideComponent G W) : Set V :=
  outsidePart G W c ∪ externalNeighborhood G (outsidePart G W c)

/-- Extend a component coloring over the core by retaining the core colors. -/
noncomputable def extendComponentColoring (W : Set V)
    (g : (G.induce W).Coloring C) (c : OutsideComponent G W)
    (f : (G.induce (componentClosedSet G W c)).Coloring C)
    (hfix : ∀ v (hv : v ∈ externalNeighborhood G (outsidePart G W c)),
      f ⟨v, Or.inr hv⟩ = g ⟨v, outsidePart_neighbors_subset_core W c hv⟩) :
    (G.induce (corePiece G W c)).Coloring C := by
  classical
  refine SimpleGraph.Coloring.mk (fun v => if hv : v.val ∈ W then g ⟨v, hv⟩
    else f ⟨v, Or.inl (v.property.resolve_left hv)⟩) ?_
  intro v w hvw
  by_cases hvW : v.val ∈ W <;> by_cases hwW : w.val ∈ W
  · simpa [hvW, hwW] using g.valid
      (show (G.induce W).Adj ⟨v.val, hvW⟩ ⟨w.val, hwW⟩ from hvw)
  · have hwC := w.property.resolve_left hwW
    have hvN : v.val ∈ externalNeighborhood G (outsidePart G W c) :=
      ⟨fun hvC => outsidePart_not_mem_core hvC hvW, w.val, hwC, hvw⟩
    simp only [hvW, hwW, dite_true, dite_false]
    rw [← hfix v.val hvN]
    exact f.valid hvw
  · have hvC := v.property.resolve_left hvW
    have hwN : w.val ∈ externalNeighborhood G (outsidePart G W c) :=
      ⟨fun hwC => outsidePart_not_mem_core hwC hwW, v.val, hvC, hvw.symm⟩
    simp only [hvW, hwW, dite_true, dite_false]
    rw [← hfix w.val hwN]
    exact f.valid hvw
  · simpa [hvW, hwW] using f.valid
      (show (G.induce (componentClosedSet G W c)).Adj
        ⟨v, Or.inl (v.property.resolve_left hvW)⟩
        ⟨w, Or.inl (w.property.resolve_left hwW)⟩ from hvw)

theorem extendComponentColoring_core (W : Set V)
    (g : (G.induce W).Coloring C) (c : OutsideComponent G W)
    (f : (G.induce (componentClosedSet G W c)).Coloring C)
    (hfix : ∀ v (hv : v ∈ externalNeighborhood G (outsidePart G W c)),
      f ⟨v, Or.inr hv⟩ = g ⟨v, outsidePart_neighbors_subset_core W c hv⟩)
    (v : V) (hv : v ∈ W) :
    extendComponentColoring W g c f hfix ⟨v, Or.inl hv⟩ = g ⟨v, hv⟩ := by
  classical
  change (if h : v ∈ W then g ⟨v, h⟩ else _) = g ⟨v, hv⟩
  simp [hv]

/-- All local extensions agree with one fixed core coloring. -/
theorem colorable_of_component_extensions (W : Set V) {q : ℕ}
    (g : (G.induce W).Coloring (Fin q))
    (hex : ∀ c : OutsideComponent G W,
      ∃ f : (G.induce (componentClosedSet G W c)).Coloring (Fin q),
        ∀ v (hv : v ∈ externalNeighborhood G (outsidePart G W c)),
          f ⟨v, Or.inr hv⟩ = g ⟨v, outsidePart_neighbors_subset_core W c hv⟩) :
    G.Colorable q := by
  classical
  choose f hfix using hex
  exact ⟨glueComponentColorings W g
    (fun c => extendComponentColoring W g c (f c) (hfix c))
    (fun c v hv => extendComponentColoring_core W g c (f c) (hfix c) v hv)⟩

/-- The closed neighborhood of a different outside component is entirely
on the G-D side. This justifies its q-colorability in the manuscript. -/
theorem other_componentClosedSet_subset (W : Set V)
    (c d : OutsideComponent G W) (hcd : c ≠ d) :
    componentClosedSet G W c ⊆ (outsidePart G W d)ᶜ := by
  intro v hv hvD
  rcases hv with hvC | hvN
  · exact hcd (outsidePart_index_unique hvC hvD)
  · exact outsidePart_not_mem_core hvD (outsidePart_neighbors_subset_core W c hvN)

noncomputable def componentPaletteSize (G : SimpleGraph V) (W : Set V)
    (d : OutsideComponent G W) : ℕ :=
  separationPaletteSize G (componentClosedSet G W d) (outsidePart G W d)ᶜ

/-- Every local graph has the same available palette q, defined using just
one fixed component and its complement. -/
theorem componentClosedSet_colorable [Finite V] (W : Set V)
    (d c : OutsideComponent G W) :
    (G.induce (componentClosedSet G W c)).Colorable (componentPaletteSize G W d) := by
  classical
  by_cases hcd : c = d
  · subst c
    exact SimpleGraph.Colorable.mono (le_max_left _ _)
      (G.induce (componentClosedSet G W d)).colorable_chromaticNumber_of_fintype
  · have hb : (G.induce (outsidePart G W d)ᶜ).Colorable (componentPaletteSize G W d) :=
      SimpleGraph.Colorable.mono (le_max_right _ _)
        (G.induce (outsidePart G W d)ᶜ).colorable_chromaticNumber_of_fintype
    exact hb.of_embedding (G.induceHomOfLE (other_componentClosedSet_subset W c d hcd))

theorem component_chromatic_max_from_extensions [Finite V]
    (W : Set V) (d : OutsideComponent G W)
    (g : (G.induce W).Coloring (Fin (componentPaletteSize G W d)))
    (hex : ∀ c : OutsideComponent G W,
      (G.induce (componentClosedSet G W c)).Colorable (componentPaletteSize G W d) →
      ∃ f : (G.induce (componentClosedSet G W c)).Coloring (Fin (componentPaletteSize G W d)),
        ∀ v (hv : v ∈ externalNeighborhood G (outsidePart G W c)),
          f ⟨v, Or.inr hv⟩ = g ⟨v, outsidePart_neighbors_subset_core W c hv⟩) :
    G.chromaticNumber = max (G.induce (componentClosedSet G W d)).chromaticNumber
      (G.induce (outsidePart G W d)ᶜ).chromaticNumber := by
  have hc := colorable_of_component_extensions W g
    (fun c => hex c (componentClosedSet_colorable W d c))
  apply le_antisymm
  · have hh := hc.chromaticNumber_le
    change G.chromaticNumber ≤ (separationPaletteSize G (componentClosedSet G W d)
      (outsidePart G W d)ᶜ : ℕ∞) at hh
    rwa [separationPaletteSize_coe] at hh
  · exact max_le
      (SimpleGraph.chromaticNumber_mono_of_embedding
        (SimpleGraph.Embedding.induce (componentClosedSet G W d)))
      (SimpleGraph.chromaticNumber_mono_of_embedding
        (SimpleGraph.Embedding.induce (outsidePart G W d)ᶜ))

/-- The final assembly of Lemma 6.1 produces an actual compliant cutset,
once the independently proved local extension theorem applies to every
component and a nonneighbor in the core ensures the second side is nonempty. -/
noncomputable def compliantSeparation_of_component_extensions
    (F : FinGraph) (W : Set (Fin F.order)) (d : OutsideComponent F.graph W)
    (g : (F.graph.induce W).Coloring (Fin (componentPaletteSize F.graph W d)))
    (hout : ∃ w ∈ W, w ∉ externalNeighborhood F.graph (outsidePart F.graph W d))
    (hex : ∀ c : OutsideComponent F.graph W,
      (F.graph.induce (componentClosedSet F.graph W c)).Colorable
        (componentPaletteSize F.graph W d) →
      ∃ f : (F.graph.induce (componentClosedSet F.graph W c)).Coloring
        (Fin (componentPaletteSize F.graph W d)),
        ∀ v (hv : v ∈ externalNeighborhood F.graph (outsidePart F.graph W c)),
          f ⟨v, Or.inr hv⟩ = g ⟨v, outsidePart_neighbors_subset_core W c hv⟩) :
    CompliantSeparation F := by
  classical
  refine {
    leftVerts := componentClosedSet F.graph W d
    rightVerts := (outsidePart F.graph W d)ᶜ
    cover := ?_
    separated := ?_
    left_exclusive_nonempty := ?_
    right_exclusive_nonempty := ?_
    chromatic_eq := component_chromatic_max_from_extensions W d g hex }
  · intro v
    by_cases hv : v ∈ outsidePart F.graph W d
    · exact Or.inl (Or.inl hv)
    · exact Or.inr hv
  · intro v w _ hvB hwB hwA hvw
    have hvD : v ∈ outsidePart F.graph W d := by simpa using hvB
    exact hwA (Or.inr ⟨hwB, v, hvD, hvw.symm⟩)
  · obtain ⟨v, hv⟩ := outsidePart_nonempty W d
    exact ⟨v, Or.inl hv, fun h => h hv⟩
  · obtain ⟨w, hwW, hwN⟩ := hout
    have hwD : w ∉ outsidePart F.graph W d := fun h => outsidePart_not_mem_core h hwW
    exact ⟨w, hwD, fun h => h.elim hwD hwN⟩

end TwoP3
