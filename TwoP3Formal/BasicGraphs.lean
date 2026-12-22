import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Tactic

/-!
# The finite basic graphs

These are unconditional facts about two explicit finite graphs. All finite
checks below use the kernel-checked `decide` tactic, not `native_decide`.
The vertices are numbered from zero in this file.
-/

namespace TwoP3

open SimpleGraph

/-- The complement of the cycle of length seven. -/
def antiC7 : SimpleGraph (Fin 7) := (cycleGraph 7)ᶜ

instance : DecidableRel antiC7.Adj := inferInstanceAs (DecidableRel ((cycleGraph 7)ᶜ).Adj)

/-- The eleven-vertex graph whose nonedges have cyclic distance one or two. -/
def T11 : SimpleGraph (Fin 11) where
  Adj u v := 3 ≤ (u.val - v.val) + (v.val - u.val) ∧
    (u.val - v.val) + (v.val - u.val) ≤ 8
  symm := by
    intro u v h
    simpa [Nat.add_comm] using h
  loopless := by
    intro u
    simp

instance : DecidableRel T11.Adj := fun u v =>
  inferInstanceAs (Decidable (3 ≤ (u.val - v.val) + (v.val - u.val) ∧
    (u.val - v.val) + (v.val - u.val) ≤ 8))

/-- The four stable sets are `{0,1}`, `{2,3}`, `{4,5}`, and `{6}`. -/
def antiC7Color (v : Fin 7) : Fin 4 := ⟨v.val / 2, by omega⟩

theorem antiC7Color_valid :
    ∀ u v, antiC7.Adj u v → antiC7Color u ≠ antiC7Color v := by
  decide

theorem antiC7_colorable_four : antiC7.Colorable 4 :=
  ⟨Coloring.mk antiC7Color (fun h => antiC7Color_valid _ _ h)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem antiC7_not_colorable_three : ¬ antiC7.Colorable 3 := by
  have h : ∀ f : Fin 7 → Fin 3,
      ¬ (∀ u v, antiC7.Adj u v → f u ≠ f v) := by
    decide +kernel
  rintro ⟨f⟩
  exact h f (fun _ _ hAdj => f.valid hAdj)

theorem antiC7_clique_number : antiC7.cliqueNum = 3 := by
  have hUpper : ∀ s : Finset (Fin 7), antiC7.IsClique s → s.card ≤ 3 := by
    decide +kernel
  have hTriangle : antiC7.IsClique ({0, 2, 4} : Finset (Fin 7)) := by decide
  apply Nat.le_antisymm
  · obtain ⟨s, hs⟩ := antiC7.exists_isNClique_cliqueNum
    simpa [hs.card_eq] using hUpper s hs.isClique
  · have h := hTriangle.card_le_cliqueNum
    simpa using h

theorem antiC7_chromatic_number : antiC7.chromaticNumber = 4 := by
  have hle := antiC7_colorable_four.chromaticNumber_le
  have hnle : ¬ antiC7.chromaticNumber ≤ (3 : ℕ) := by
    simpa only [chromaticNumber_le_iff_colorable] using antiC7_not_colorable_three
  apply le_antisymm hle
  have hlt : (3 : ℕ∞) < antiC7.chromaticNumber := lt_of_not_ge hnle
  simpa using (ENat.add_one_le_iff (by simp : (3 : ℕ∞) ≠ ⊤)).mpr hlt

/-- The stable sets are `{10,0,1}`, `{2,3,4}`, `{5,6,7}`, `{8,9}`. -/
def T11Color : Fin 11 → Fin 4 :=
  ![0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 0]

theorem T11Color_valid : ∀ u v, T11.Adj u v → T11Color u ≠ T11Color v := by
  decide

theorem T11_colorable_four : T11.Colorable 4 :=
  ⟨Coloring.mk T11Color (fun h => T11Color_valid _ _ h)⟩

/-- The ordered bag indices `1,2,4,5,7,8,10` of the manuscript. -/
def antiC7ToT11 : Fin 7 → Fin 11 := ![0, 1, 3, 4, 6, 7, 9]

theorem antiC7ToT11_injective : Function.Injective antiC7ToT11 := by decide

theorem antiC7ToT11_adj :
    ∀ u v, T11.Adj (antiC7ToT11 u) (antiC7ToT11 v) ↔ antiC7.Adj u v := by
  decide

/-- An induced copy of the seven-antihole in `T11`. -/
def antiC7EmbeddingT11 : antiC7 ↪g T11 where
  toFun := antiC7ToT11
  inj' := antiC7ToT11_injective
  map_rel_iff' := antiC7ToT11_adj _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T11_clique_number : T11.cliqueNum = 3 := by
  have hUpper : ∀ s : Finset (Fin 11), T11.IsClique s → s.card ≤ 3 := by
    decide +kernel
  have hTriangle : T11.IsClique ({0, 3, 6} : Finset (Fin 11)) := by decide
  apply Nat.le_antisymm
  · obtain ⟨s, hs⟩ := T11.exists_isNClique_cliqueNum
    simpa [hs.card_eq] using hUpper s hs.isClique
  · have h := hTriangle.card_le_cliqueNum
    simpa using h

theorem T11_chromatic_number : T11.chromaticNumber = 4 := by
  apply le_antisymm T11_colorable_four.chromaticNumber_le
  simpa [antiC7_chromatic_number] using
    chromaticNumber_mono_of_embedding antiC7EmbeddingT11

end TwoP3
