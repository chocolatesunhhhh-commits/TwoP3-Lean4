import TwoP3Formal.BasicGraphs

/-!
# Stable-bag blowups and the `T11`-type class

Pulling a graph back along a surjective bag map replaces each vertex by a
nonempty stable bag. Adjacency between two bags is exactly adjacency between
their labels. The generic lemmas prove that this operation preserves the
chromatic number and, for finite graphs, the clique number. They also construct
an induced copy of the original graph by choosing one vertex in each bag.

Specializing these results to `T11` proves the claims for the entire `T11`-type
class, not only for the eleven-vertex graph.
-/

namespace TwoP3

open SimpleGraph

variable {V W : Type*}

/-- Choose one representative from each nonempty bag. -/
noncomputable def comapSectionEmbedding (H : SimpleGraph W)
    (b : V → W) (hb : Function.Surjective b) : H ↪g H.comap b where
  toFun := Function.surjInv hb
  inj' := Function.injective_surjInv hb
  map_rel_iff' := by
    intro u v
    change H.Adj (b (Function.surjInv hb u)) (b (Function.surjInv hb v)) ↔ H.Adj u v
    rw [Function.surjInv_eq hb u, Function.surjInv_eq hb v]

/-- A graph homomorphism is injective on every clique. -/
theorem cliqueNum_le_of_hom [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    G.cliqueNum ≤ H.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hinj : Set.InjOn f (s : Set V) := by
    intro u hu v hv heq
    by_contra hne
    exact H.ne_of_adj (f.map_rel (hs.isClique hu hv hne)) heq
  have hclique : H.IsClique (s.image f : Set W) := by
    intro u hu v hv hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    exact f.map_rel (hs.isClique ha hc (fun hac => hne (congrArg f hac)))
  have hcard := hclique.card_le_cliqueNum
  simpa [Finset.card_image_of_injOn hinj, hs.card_eq] using hcard

/-- A surjective stable-bag blowup preserves the chromatic number. -/
theorem chromaticNumber_comap_surjective (H : SimpleGraph W)
    (b : V → W) (hb : Function.Surjective b) :
    (H.comap b).chromaticNumber = H.chromaticNumber := by
  apply le_antisymm
  · apply chromaticNumber_le_of_forall_imp
    intro n hn
    obtain ⟨f⟩ := hn
    exact ⟨Coloring.mk (fun v => f (b v)) (fun h => f.valid h)⟩
  · exact chromaticNumber_mono_of_embedding (comapSectionEmbedding H b hb)

/-- A finite surjective stable-bag blowup preserves the clique number. -/
theorem cliqueNum_comap_surjective [Finite V] [Finite W]
    (H : SimpleGraph W) (b : V → W) (hb : Function.Surjective b) :
    (H.comap b).cliqueNum = H.cliqueNum := by
  apply Nat.le_antisymm
  · exact cliqueNum_le_of_hom (⟨b, fun h => h⟩ : H.comap b →g H)
  · exact cliqueNum_le_of_hom (comapSectionEmbedding H b hb).toHom

/-- The graph described by a `T11` bag map. Surjectivity means all bags are nonempty. -/
def T11Blowup (b : V → Fin 11) : SimpleGraph V := T11.comap b

theorem T11Blowup_adj_iff (b : V → Fin 11) (u v : V) :
    (T11Blowup b).Adj u v ↔ T11.Adj (b u) (b v) := Iff.rfl

/-- Vertices with the same bag label are nonadjacent. -/
theorem T11Blowup_not_adj_of_same_bag (b : V → Fin 11)
    {u v : V} (h : b u = b v) : ¬ (T11Blowup b).Adj u v := by
  simp [T11Blowup, h]

theorem T11Blowup_chromatic_number (b : V → Fin 11)
    (hb : Function.Surjective b) : (T11Blowup b).chromaticNumber = 4 := by
  rw [T11Blowup, chromaticNumber_comap_surjective T11 b hb, T11_chromatic_number]

theorem T11Blowup_clique_number [Finite V] (b : V → Fin 11)
    (hb : Function.Surjective b) : (T11Blowup b).cliqueNum = 3 := by
  rw [T11Blowup, cliqueNum_comap_surjective T11 b hb, T11_clique_number]

/-- Every `T11`-type graph contains an induced antihole of length seven. -/
noncomputable def antiC7EmbeddingT11Blowup (b : V → Fin 11)
    (hb : Function.Surjective b) : antiC7 ↪g T11Blowup b :=
  (comapSectionEmbedding T11 b hb).comp antiC7EmbeddingT11

end TwoP3
