import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finite.Sum

/-!
# Complete joins of finite simple graphs

The complete join keeps the two original graphs and places every edge between
their disjoint vertex sets. Its chromatic number and clique number are additive.
-/

namespace TwoP3

open SimpleGraph

variable {α β γ δ : Type*}

/-- The complete join of two graphs, on their disjoint vertex sets. -/
def join (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α ⊕ β) where
  Adj
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr a, Sum.inr b => H.Adj a b
    | _, _ => True
  symm := by
    rintro (a | a) (b | b) hab
    · exact G.symm hab
    · trivial
    · trivial
    · exact H.symm hab
  loopless := by
    rintro (a | a)
    · exact G.loopless a
    · exact H.loopless a

instance (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (join G H).Adj := by
  rintro (a | a) (b | b) <;> dsimp [join] <;> infer_instance

@[simp] theorem join_adj_inl_inl (G : SimpleGraph α) (H : SimpleGraph β) (a b : α) :
    (join G H).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a b := Iff.rfl

@[simp] theorem join_adj_inr_inr (G : SimpleGraph α) (H : SimpleGraph β) (a b : β) :
    (join G H).Adj (Sum.inr a) (Sum.inr b) ↔ H.Adj a b := Iff.rfl

@[simp] theorem join_adj_inl_inr (G : SimpleGraph α) (H : SimpleGraph β) (a : α) (b : β) :
    (join G H).Adj (Sum.inl a) (Sum.inr b) := trivial

@[simp] theorem join_adj_inr_inl (G : SimpleGraph α) (H : SimpleGraph β) (a : β) (b : α) :
    (join G H).Adj (Sum.inr a) (Sum.inl b) := trivial

/-- The induced embedding of the left graph into its join. -/
def joinInl (G : SimpleGraph α) (H : SimpleGraph β) : G ↪g join G H where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- The induced embedding of the right graph into its join. -/
def joinInr (G : SimpleGraph α) (H : SimpleGraph β) : H ↪g join G H where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

/-- Proper colorings of the summands combine using disjoint color types. -/
def joinColoring {G : SimpleGraph α} {H : SimpleGraph β}
    (cG : G.Coloring γ) (cH : H.Coloring δ) : (join G H).Coloring (γ ⊕ δ) :=
  Coloring.mk (Sum.map cG cH) <| by
    rintro (a | a) (b | b) hab
    · exact fun h => cG.valid hab (Sum.inl.inj h)
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact fun h => cH.valid hab (Sum.inr.inj h)

theorem colorable_join {G : SimpleGraph α} {H : SimpleGraph β} {n m : ℕ}
    (hG : G.Colorable n) (hH : H.Colorable m) : (join G H).Colorable (n + m) := by
  simpa using (joinColoring hG.some hH.some).colorable

/-- The two component color images of a join coloring are disjoint. -/
theorem join_coloring_disjoint [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {n : ℕ}
    (c : (join G H).Coloring (Fin n)) :
    Disjoint (Finset.univ.image (fun a => c (Sum.inl a)))
      (Finset.univ.image (fun b => c (Sum.inr b))) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
  exact c.valid (join_adj_inl_inr G H a b) (ha.trans hb.symm)

/-- Every coloring of a join uses at least the sum of the chromatic numbers. -/
theorem chromaticNumber_add_le_of_join_colorable [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {n : ℕ}
    (hc : (join G H).Colorable n) : G.chromaticNumber + H.chromaticNumber ≤ n := by
  classical
  let c := hc.some
  let s : Finset (Fin n) := Finset.univ.image (fun a => c (Sum.inl a))
  let t : Finset (Fin n) := Finset.univ.image (fun b => c (Sum.inr b))
  let cG : G.Coloring s := Coloring.mk
    (fun a => ⟨c (Sum.inl a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
    (fun {a b} hab h => c.valid
      ((join_adj_inl_inl G H a b).mpr hab) (congrArg Subtype.val h))
  let cH : H.Coloring t := Coloring.mk
    (fun b => ⟨c (Sum.inr b), Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
    (fun {a b} hab h => c.valid
      ((join_adj_inr_inr G H a b).mpr hab) (congrArg Subtype.val h))
  have hs : G.chromaticNumber ≤ s.card := by simpa using cG.colorable.chromaticNumber_le
  have ht : H.chromaticNumber ≤ t.card := by simpa using cH.colorable.chromaticNumber_le
  have hst : Disjoint s t := join_coloring_disjoint c
  have hcard : s.card + t.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hst]
    exact (Finset.card_le_univ (s ∪ t)).trans_eq (Fintype.card_fin n)
  calc
    G.chromaticNumber + H.chromaticNumber ≤ (s.card : ℕ∞) + t.card := add_le_add hs ht
    _ = ((s.card + t.card : ℕ) : ℕ∞) := by simp
    _ ≤ n := by exact_mod_cast hcard

/-- Chromatic number is additive under the complete join. -/
theorem chromaticNumber_join [Finite α] [Finite β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    (join G H).chromaticNumber = G.chromaticNumber + H.chromaticNumber := by
  letI := Fintype.ofFinite α
  letI := Fintype.ofFinite β
  apply le_antisymm
  · have h := colorable_join G.colorable_chromaticNumber_of_fintype
      H.colorable_chromaticNumber_of_fintype
    have hG : G.chromaticNumber ≠ ⊤ :=
      (G.colorable_of_fintype.chromaticNumber_le.trans_lt (WithTop.coe_lt_top _)).ne
    have hH : H.chromaticNumber ≠ ⊤ :=
      (H.colorable_of_fintype.chromaticNumber_le.trans_lt (WithTop.coe_lt_top _)).ne
    simpa only [Nat.cast_add, ENat.coe_toNat hG, ENat.coe_toNat hH] using h.chromaticNumber_le
  · change G.chromaticNumber + H.chromaticNumber ≤
      ⨅ n ∈ {n | (join G H).Colorable n}, (n : ℕ∞)
    simp only [le_iInf_iff, Set.mem_setOf_eq]
    intro n hc
    exact chromaticNumber_add_le_of_join_colorable hc

/-- A clique in a join is exactly a clique on each side. -/
theorem join_isClique_iff (G : SimpleGraph α) (H : SimpleGraph β)
    (s : Finset (α ⊕ β)) :
    (join G H).IsClique s ↔ G.IsClique s.toLeft ∧ H.IsClique s.toRight := by
  constructor
  · intro hs
    constructor
    · intro a ha b hb hab
      exact hs (by simpa using ha) (by simpa using hb) (by simpa using hab)
    · intro a ha b hb hab
      exact hs (by simpa using ha) (by simpa using hb) (by simpa using hab)
  · rintro ⟨hG, hH⟩ (a | a) ha (b | b) hb hab
    · exact hG (by simpa using ha) (by simpa using hb) (by simpa using hab)
    · trivial
    · trivial
    · exact hH (by simpa using ha) (by simpa using hb) (by simpa using hab)

/-- Clique number is additive under the complete join. -/
theorem cliqueNum_join [Finite α] [Finite β] (G : SimpleGraph α) (H : SimpleGraph β) :
    (join G H).cliqueNum = G.cliqueNum + H.cliqueNum := by
  apply Nat.le_antisymm
  · obtain ⟨s, hs⟩ := (join G H).exists_isNClique_cliqueNum
    obtain ⟨hG, hH⟩ := (join_isClique_iff G H s).mp hs.isClique
    calc
      (join G H).cliqueNum = s.card := hs.card_eq.symm
      _ = s.toLeft.card + s.toRight.card := Finset.card_toLeft_add_card_toRight.symm
      _ ≤ G.cliqueNum + H.cliqueNum := Nat.add_le_add hG.card_le_cliqueNum hH.card_le_cliqueNum
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨t, ht⟩ := H.exists_isNClique_cliqueNum
    have hst : (join G H).IsClique (s.disjSum t) := by
      rw [join_isClique_iff]
      simpa using And.intro hs.isClique ht.isClique
    calc
      G.cliqueNum + H.cliqueNum = (s.disjSum t).card := by
        rw [Finset.card_disjSum, hs.card_eq, ht.card_eq]
      _ ≤ (join G H).cliqueNum := hst.card_le_cliqueNum

/-- The complete finite graph has clique number equal to its order. -/
theorem cliqueNum_top [Fintype α] : (⊤ : SimpleGraph α).cliqueNum = Fintype.card α := by
  classical
  apply Nat.le_antisymm
  · obtain ⟨s, hs⟩ := (⊤ : SimpleGraph α).exists_isNClique_cliqueNum
    exact hs.card_eq ▸ Finset.card_le_univ s
  · have h : (⊤ : SimpleGraph α).IsClique (Finset.univ : Finset α) := by
      intro a _ b _ hab
      exact hab
    simpa using h.card_le_cliqueNum

@[simp] theorem chromaticNumber_join_complete [Finite α] (G : SimpleGraph α) (m : ℕ) :
    (join G (⊤ : SimpleGraph (Fin m))).chromaticNumber = G.chromaticNumber + m := by
  simp [chromaticNumber_join]

@[simp] theorem cliqueNum_join_complete [Finite α] (G : SimpleGraph α) (m : ℕ) :
    (join G (⊤ : SimpleGraph (Fin m))).cliqueNum = G.cliqueNum + m := by
  simp [cliqueNum_join, cliqueNum_top]

/-- Any induced copy of a join gives the corresponding chromatic lower bound. -/
theorem chromaticNumber_add_le_of_join_embedding [Finite α] [Finite β]
    {G : SimpleGraph α} {H : SimpleGraph β} {K : SimpleGraph γ}
    (f : join G H ↪g K) : G.chromaticNumber + H.chromaticNumber ≤ K.chromaticNumber := by
  rw [← chromaticNumber_join]
  exact SimpleGraph.chromaticNumber_mono_of_embedding f

/-- Adjoining a complete graph of order `m` increases every induced-copy
chromatic lower bound by exactly `m`. -/
theorem chromaticNumber_add_le_of_join_complete_embedding [Finite α]
    {G : SimpleGraph α} {K : SimpleGraph β} {m : ℕ}
    (f : join G (⊤ : SimpleGraph (Fin m)) ↪g K) :
    G.chromaticNumber + m ≤ K.chromaticNumber := by
  simpa using chromaticNumber_add_le_of_join_embedding f

end TwoP3
