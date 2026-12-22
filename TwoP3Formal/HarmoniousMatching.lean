import TwoP3Formal.Harmonious

/-! Matching a harmonious boundary to an already fixed coloring. -/
namespace TwoP3
open SimpleGraph
variable {V I C : Type*} {G : SimpleGraph V} {X : I → Set V}

/-- A fixed coloring of a harmonious boundary extends whenever it is
constant on each part and the ambient graph already admits the palette. -/
theorem HarmoniousPartition.exists_coloring_agree [Finite V] [Finite C]
    (hX : HarmoniousPartition G X) (U : Set V) (hXU : ∀ i, X i ⊆ U)
    (target : (G.induce U).Coloring C)
    (hmono : ∀ i u v (hu : u ∈ X i) (hv : v ∈ X i),
      target ⟨u, hXU i hu⟩ = target ⟨v, hXU i hv⟩)
    (c₀ : G.Coloring C) :
    ∃ c : G.Coloring C, ∀ i v (hv : v ∈ X i),
      c v = target ⟨v, hXU i hv⟩ := by
  classical
  let rep (i : I) : V := Classical.choose (hX.nonempty i)
  have hrep (i : I) : rep i ∈ X i := Classical.choose_spec (hX.nonempty i)
  let label : I ↪ C := {
    toFun := fun i => target ⟨rep i, hXU i (hrep i)⟩
    inj' := by
      intro i j he
      apply Classical.byContradiction
      intro hij
      exact target.valid (v := ⟨rep i,hXU i (hrep i)⟩)
        (w := ⟨rep j,hXU j (hrep j)⟩) (hX.complete hij (hrep i) (hrep j)) he }
  obtain ⟨c, hc⟩ := hX.exists_coloring_for_labels label c₀
  refine ⟨c, ?_⟩
  intro i v hv
  exact (hc i v hv).trans (hmono i (rep i) v (hrep i) hv)

end TwoP3
