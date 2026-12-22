import TwoP3Formal.Kempe

/-!
# Harmonious sets can be made monochromatic part by part

The parity condition here is the local condition in the manuscript: only
induced paths with interior outside the union of the parts are constrained.
The proof maximizes the number of vertices assigned their prescribed part
color and makes a strict improvement by a Kempe swap whenever necessary.
-/

namespace TwoP3

open SimpleGraph

variable {V I C : Type*} {G : SimpleGraph V} {X : I → Set V}

/-- A nonempty-part harmonious partition. Pairwise disjointness follows from
the completeness condition and the absence of loops. -/
structure HarmoniousPartition (G : SimpleGraph V) (X : I → Set V) : Prop where
  nonempty : ∀ i, (X i).Nonempty
  complete : ∀ ⦃i j : I⦄, i ≠ j → ∀ ⦃u v : V⦄,
    u ∈ X i → v ∈ X j → G.Adj u v
  even : ∀ i, EvenPathsOutside G (X i) (⋃ j, X j)

theorem HarmoniousPartition.index_eq (hX : HarmoniousPartition G X)
    {i j : I} {v : V} (hi : v ∈ X i) (hj : v ∈ X j) : i = j := by
  by_contra h
  exact G.loopless v (hX.complete h hi hj)

theorem HarmoniousPartition.disjoint (hX : HarmoniousPartition G X) :
    Pairwise (fun i j => Disjoint (X i) (X j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr (fun _ hi hj => hij (hX.index_eq hi hj))

theorem HarmoniousPartition.complete_union_diff (hX : HarmoniousPartition G X) (i : I)
    {u v : V} (hu : u ∈ X i) (hv : v ∈ ⋃ j, X j) (hvnot : v ∉ X i) : G.Adj u v := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  exact hX.complete (i := i) (j := j) (fun h => hvnot (h.symm ▸ hj)) hu hj

theorem HarmoniousPartition.kempe_sameColor (hX : HarmoniousPartition G X)
    (c : G.Coloring C) (a b : C) (i : I) {u v : V}
    (hu : u ∈ X i) (hv : v ∈ X i) (hconn : KempeConnected c a b u v) : c u = c v :=
  kempe_sameColor_of_evenPathsOutside c a b (X i) (⋃ j, X j)
    (fun {_ _} hx hy hn => hX.complete_union_diff i hx hy hn) (hX.even i) hu hv hconn

/-- Vertices already bearing their prescribed part color. -/
noncomputable def compliantVertices [Fintype V] (X : I → Set V) (label : I ↪ C)
    (c : G.Coloring C) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ i, v ∈ X i ∧ c v = label i)

@[simp] theorem mem_compliantVertices [Fintype V] (label : I ↪ C) (c : G.Coloring C)
    {v : V} : v ∈ compliantVertices X label c ↔ ∃ i, v ∈ X i ∧ c v = label i := by
  classical
  simp [compliantVertices]

/-- Prescribed distinct part colors can all be realized without enlarging
the palette. This is the maximal-compliance claim in Lemma 2.1. -/
theorem HarmoniousPartition.exists_coloring_for_labels [Finite V] [Finite C]
    (hX : HarmoniousPartition G X) (label : I ↪ C) (c₀ : G.Coloring C) :
    ∃ c : G.Coloring C, ∀ i v, v ∈ X i → c v = label i := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype C := Fintype.ofFinite C
  letI : Nonempty (G.Coloring C) := ⟨c₀⟩
  obtain ⟨c, hc⟩ := Finite.exists_max (fun c : G.Coloring C =>
    (compliantVertices X label c).card)
  refine ⟨c, ?_⟩
  intro i v hv
  by_contra hbad
  let a := label i
  let b := c v
  have hno : ∀ u, u ∈ compliantVertices X label c → ¬ KempeConnected c a b v u := by
    intro u hu hconn
    obtain ⟨j, huj, hcolor⟩ := (mem_compliantVertices label c).mp hu
    rcases hconn.right_mem with hua | hub
    · have hji : j = i := label.injective (hcolor.symm.trans hua)
      subst j
      exact hbad ((hX.kempe_sameColor c a b i hv huj hconn).trans hua)
    · have hij : i ≠ j := by
        intro hij
        subst j
        exact hbad (hub.symm.trans hcolor)
      exact c.valid (hX.complete hij hv huj) hub.symm
  let c' := kempeSwap c a b v
  have hsub : compliantVertices X label c ⊆ compliantVertices X label c' := by
    intro u hu
    obtain ⟨j, huj, hcolor⟩ := (mem_compliantVertices label c).mp hu
    apply (mem_compliantVertices label c').mpr
    refine ⟨j, huj, ?_⟩
    change kempeSwap c a b v u = label j
    rw [kempeSwap_of_not_connected c a b v u (hno u hu)]
    exact hcolor
  have hvnew : v ∈ compliantVertices X label c' := by
    apply (mem_compliantVertices label c').mpr
    refine ⟨i, hv, ?_⟩
    change kempeSwap c a b v v = label i
    rw [kempeSwap_of_connected c a b v v
      (KempeConnected.refl c a b (Or.inr rfl))]
    exact Equiv.swap_apply_right a b
  have hvold : v ∉ compliantVertices X label c := by
    intro h
    obtain ⟨j, hvj, hcolor⟩ := (mem_compliantVertices label c).mp h
    exact hbad ((hX.index_eq hv hvj) ▸ hcolor)
  have hstrict : compliantVertices X label c ⊂ compliantVertices X label c' := by
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hvold (heq ▸ hvnew)⟩
  exact (not_lt_of_ge (hc c')) (Finset.card_lt_card hstrict)

/-- Choose distinct available colors using one representative from each
nonempty complete part. -/
noncomputable def HarmoniousPartition.labels (hX : HarmoniousPartition G X)
    (c : G.Coloring C) : I ↪ C where
  toFun i := c (hX.nonempty i).choose
  inj' := by
    intro i j hij
    by_contra hne
    exact c.valid (hX.complete hne (hX.nonempty i).choose_spec
      (hX.nonempty j).choose_spec) hij

/-- Lemma 2.1: every harmonious part can be made monochromatic using the
original palette. The empty family and zero-color case are included. -/
theorem HarmoniousPartition.exists_monochromatic_coloring [Finite V] [Finite C]
    (hX : HarmoniousPartition G X) (c₀ : G.Coloring C) :
    ∃ c : G.Coloring C, ∀ i u v, u ∈ X i → v ∈ X i → c u = c v := by
  obtain ⟨c, hc⟩ := hX.exists_coloring_for_labels (hX.labels c₀) c₀
  exact ⟨c, fun i u v hu hv => (hc i u hu).trans (hc i v hv).symm⟩

theorem HarmoniousPartition.colorable_monochromatic [Finite V] {k : ℕ}
    (hX : HarmoniousPartition G X) (hc : G.Colorable k) :
    ∃ c : G.Coloring (Fin k), ∀ i u v, u ∈ X i → v ∈ X i → c u = c v := by
  obtain ⟨c⟩ := hc
  exact hX.exists_monochromatic_coloring c

/-- The number of nonempty complete parts does not exceed any available
finite palette. -/
theorem HarmoniousPartition.card_parts_le [Fintype I] [Fintype C]
    (hX : HarmoniousPartition G X) (c : G.Coloring C) : Fintype.card I ≤ Fintype.card C :=
  Fintype.card_le_of_injective (hX.labels c) (hX.labels c).injective

/-- The parts viewed inside an induced vertex set. -/
def inducedParts (X : I → Set V) (A : Set V) : I → Set A :=
  fun i => {v | v.val ∈ X i}

/-- The local harmonious conditions restrict to every induced subgraph that
contains all parts. -/
theorem HarmoniousPartition.induce (hX : HarmoniousPartition G X) (A : Set V)
    (hsub : ∀ i, X i ⊆ A) :
    HarmoniousPartition (G.induce A) (inducedParts X A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨v, hv⟩ := hX.nonempty i
    exact ⟨⟨v, hsub i hv⟩, hv⟩
  · intro i j hij u v hu hv
    exact hX.complete hij hu hv
  · intro i u v hu hv p hp hout
    let q := p.map (SimpleGraph.Embedding.induce A).toHom
    have hq : InducedWalk q := hp.map (SimpleGraph.Embedding.induce A)
    have hqout : InteriorOutside q (⋃ j, X j) := by
      intro t ht hl hm
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
      have hm' : p.getVert t ∈ ⋃ j, inducedParts X A j := by
        apply Set.mem_iUnion.mpr
        refine ⟨j, ?_⟩
        simpa [q, inducedParts] using hj
      exact hout t ht (by simpa [q] using hl) hm'
    have hh := hX.even i hu hv q hq hqout
    simpa [q] using hh

/-- Both sides of a harmonious cutset can be colored with the same prescribed
part colors. This is the actual color matching conclusion, before gluing. -/
theorem HarmoniousPartition.compatible_side_colorings [Finite V]
    (hX : HarmoniousPartition G X) {A B : Set V}
    (hcut : A ∩ B = ⋃ i, X i) {k : ℕ}
    (hA : (G.induce A).Colorable k) (hB : (G.induce B).Colorable k) :
    ∃ (cA : (G.induce A).Coloring (Fin k)) (cB : (G.induce B).Coloring (Fin k)),
      CompatibleSideColorings cA cB := by
  have hsubA : ∀ i, X i ⊆ A := by
    intro i v hv
    have hh : v ∈ A ∩ B := hcut.symm ▸ Set.mem_iUnion.mpr ⟨i, hv⟩
    exact hh.1
  have hsubB : ∀ i, X i ⊆ B := by
    intro i v hv
    have hh : v ∈ A ∩ B := hcut.symm ▸ Set.mem_iUnion.mpr ⟨i, hv⟩
    exact hh.2
  obtain ⟨a⟩ := hA
  obtain ⟨b⟩ := hB
  let label := (hX.induce A hsubA).labels a
  obtain ⟨cA, hcA⟩ := (hX.induce A hsubA).exists_coloring_for_labels label a
  obtain ⟨cB, hcB⟩ := (hX.induce B hsubB).exists_coloring_for_labels label b
  refine ⟨cA, cB, ?_⟩
  intro v hvA hvB
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show v ∈ ⋃ i, X i from hcut ▸ ⟨hvA, hvB⟩)
  exact (hcA i ⟨v, hvA⟩ hi).trans (hcB i ⟨v, hvB⟩ hi).symm

/-- The harmonious special case of the cutset color-matching lemma. -/
theorem HarmoniousPartition.colorable_of_sides [Finite V]
    (hX : HarmoniousPartition G X) {A B : Set V}
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G A B)
    (hcut : A ∩ B = ⋃ i, X i) {k : ℕ}
    (hA : (G.induce A).Colorable k) (hB : (G.induce B).Colorable k) : G.Colorable k := by
  obtain ⟨cA, cB, hc⟩ := hX.compatible_side_colorings hcut hA hB
  exact colorable_of_compatible_side_colorings hcover hsep cA cB hc

/-- Every harmonious cutset satisfies the chromatic maximum equality. -/
theorem HarmoniousPartition.chromaticNumber_eq_max [Finite V]
    (hX : HarmoniousPartition G X) {A B : Set V}
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G A B)
    (hcut : A ∩ B = ⋃ i, X i) :
    G.chromaticNumber = max (G.induce A).chromaticNumber (G.induce B).chromaticNumber := by
  apply (chromaticNumber_eq_max_iff_compatible_side_colorings hcover hsep).mpr
  apply hX.compatible_side_colorings hcut
  · apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
    rw [separationPaletteSize_coe]
    exact le_max_left _ _
  · apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
    rw [separationPaletteSize_coe]
    exact le_max_right _ _

end TwoP3
