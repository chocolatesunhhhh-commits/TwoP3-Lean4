import TwoP3Formal.Separation
import TwoP3Formal.Framework

/-!
# Actual compliant separations and the finite-graph induction interface

A compliant separation consists of two covering vertex sets whose exclusive
parts are nonempty and anticomplete, together with the chromatic maximum
equality. Reindexing each induced side graph gives the proper induced graphs
required by `FinGraph.Split`.
-/

namespace TwoP3

namespace FinGraph

variable {V : Type*} [Fintype V]

/-- Present a graph on any finite vertex type as a graph on `Fin (card V)`. -/
noncomputable def ofFintype (H : SimpleGraph V) : FinGraph where
  order := Fintype.card V
  graph := H.overFin rfl

/-- The reindexing preserves all adjacency and nonadjacency relations. -/
noncomputable def ofFintypeIso (H : SimpleGraph V) : H ≃g (ofFintype H).graph :=
  H.overFinIso rfl

@[simp] theorem order_ofFintype (H : SimpleGraph V) :
    (ofFintype H).order = Fintype.card V := rfl

theorem chromaticNumber_ofFintype (H : SimpleGraph V) :
    (ofFintype H).graph.chromaticNumber = H.chromaticNumber := by
  apply le_antisymm
  · exact SimpleGraph.chromaticNumber_mono_of_embedding (ofFintypeIso H).symm.toEmbedding
  · exact SimpleGraph.chromaticNumber_mono_of_embedding (ofFintypeIso H).toEmbedding

@[simp] theorem chi_ofFintype (H : SimpleGraph V) :
    (ofFintype H).chi = H.chromaticNumber.toNat :=
  congrArg ENat.toNat (chromaticNumber_ofFintype H)

end FinGraph

/-- A compliant separation on the actual vertices of `G`.
The intersection is the cutset; each exclusive side contains a vertex. -/
structure CompliantSeparation (G : FinGraph) where
  leftVerts : Set (Fin G.order)
  rightVerts : Set (Fin G.order)
  cover : ∀ v, v ∈ leftVerts ∨ v ∈ rightVerts
  separated : SeparatedSides G.graph leftVerts rightVerts
  left_exclusive_nonempty : (leftVerts \ rightVerts).Nonempty
  right_exclusive_nonempty : (rightVerts \ leftVerts).Nonempty
  chromatic_eq : G.graph.chromaticNumber =
    max (G.graph.induce leftVerts).chromaticNumber
      (G.graph.induce rightVerts).chromaticNumber

namespace CompliantSeparation

variable {G : FinGraph}

/-- Compatible side colorings with the common optimal palette provide the
chromatic equality required for a compliant separation. -/
noncomputable def ofCompatibleColorings
    (A B : Set (Fin G.order))
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G.graph A B)
    (hleft : (A \ B).Nonempty) (hright : (B \ A).Nonempty)
    (cA : (G.graph.induce A).Coloring (Fin (separationPaletteSize G.graph A B)))
    (cB : (G.graph.induce B).Coloring (Fin (separationPaletteSize G.graph A B)))
    (hcompat : CompatibleSideColorings cA cB) : CompliantSeparation G where
  leftVerts := A
  rightVerts := B
  cover := hcover
  separated := hsep
  left_exclusive_nonempty := hleft
  right_exclusive_nonempty := hright
  chromatic_eq :=
    chromaticNumber_eq_max_of_compatible_side_colorings hcover hsep cA cB hcompat

/-- An actual compliant separation supplies both proper induced side graphs
and the chromatic maximum equality used by the final induction. -/
noncomputable def toSplit (s : CompliantSeparation G) : FinGraph.Split G := by
  classical
  let L := FinGraph.ofFintype (G.graph.induce s.leftVerts)
  let R := FinGraph.ofFintype (G.graph.induce s.rightVerts)
  refine
    { left := L
      right := R
      left_smaller := ?_
      right_smaller := ?_
      left_embedding := ?_
      right_embedding := ?_
      chi_eq := ?_ }
  · obtain ⟨v, hvRight, hvNotLeft⟩ := s.right_exclusive_nonempty
    simpa [L] using (Fintype.card_subtype_lt (p := fun v => v ∈ s.leftVerts) hvNotLeft)
  · obtain ⟨v, hvLeft, hvNotRight⟩ := s.left_exclusive_nonempty
    simpa [R] using (Fintype.card_subtype_lt (p := fun v => v ∈ s.rightVerts) hvNotRight)
  · exact (SimpleGraph.Embedding.induce s.leftVerts).comp
      (FinGraph.ofFintypeIso (G.graph.induce s.leftVerts)).symm.toEmbedding
  · exact (SimpleGraph.Embedding.induce s.rightVerts).comp
      (FinGraph.ofFintypeIso (G.graph.induce s.rightVerts)).symm.toEmbedding
  · change G.chi = max (FinGraph.ofFintype (G.graph.induce s.leftVerts)).chi
      (FinGraph.ofFintype (G.graph.induce s.rightVerts)).chi
    rw [FinGraph.chi_ofFintype, FinGraph.chi_ofFintype]
    exact (chromaticNumber_toNat_eq_max_iff_compatible_side_colorings
      s.cover s.separated).mpr
      ((chromaticNumber_eq_max_iff_compatible_side_colorings s.cover s.separated).mp
        s.chromatic_eq)

theorem nonempty_split (h : Nonempty (CompliantSeparation G)) : Nonempty (FinGraph.Split G) :=
  h.map toSplit

end CompliantSeparation

end TwoP3
