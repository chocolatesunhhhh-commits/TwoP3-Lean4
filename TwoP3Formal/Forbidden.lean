import TwoP3Formal.BasicGraphs
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic

/-!
# The forbidden induced graph and odd antiholes

The class is defined by excluding the complement of two disjoint three-vertex
paths and all induced odd cycles of length at least five. An explicit six-vertex
embedding excludes antiholes of length at least nine.
-/

namespace TwoP3

open SimpleGraph

variable {α β : Type*}

/-- The path with vertices `0, 1, 2` in that order. -/
def P3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun u v => u.val + 1 = v.val)

instance : DecidableRel P3.Adj := by
  intro u v
  dsimp [P3, SimpleGraph.fromRel]
  infer_instance

/-- Two disjoint three-vertex paths. -/
def twoP3 : SimpleGraph (Fin 3 ⊕ Fin 3) := P3 ⊕g P3

instance : DecidableRel twoP3.Adj := by
  rintro (a | a) (b | b) <;> dsimp [twoP3, SimpleGraph.sum] <;> infer_instance

/-- The forbidden six-vertex induced subgraph. -/
def forbidden : SimpleGraph (Fin 3 ⊕ Fin 3) := twoP3ᶜ

instance : DecidableRel forbidden.Adj :=
  inferInstanceAs (DecidableRel twoP3ᶜ.Adj)

/-- There is no induced odd cycle of length at least five. -/
def OddHoleFree (G : SimpleGraph α) : Prop :=
  ∀ n, 5 ≤ n → Odd n → ¬Nonempty (cycleGraph n ↪g G)

/-- The graph class studied in the manuscript. -/
def Admissible (G : SimpleGraph α) : Prop :=
  (¬Nonempty (forbidden ↪g G)) ∧ OddHoleFree G

/-- Exclusion of odd holes passes to every induced subgraph. -/
theorem OddHoleFree.of_embedding {G : SimpleGraph α} {H : SimpleGraph β}
    (hH : OddHoleFree H) (f : G ↪g H) : OddHoleFree G := by
  rintro n hn ho ⟨e⟩
  exact hH n hn ho ⟨f.comp e⟩

/-- Both forbidden induced subgraph conditions are hereditary. -/
theorem Admissible.of_embedding {G : SimpleGraph α} {H : SimpleGraph β}
    (hH : Admissible H) (f : G ↪g H) : Admissible G := by
  constructor
  · rintro ⟨e⟩
    exact hH.1 ⟨f.comp e⟩
  · exact hH.2.of_embedding f

/-- In the first seven vertices of a cycle of length at least nine, adjacency
is ordinary consecutive-index adjacency; there is no wraparound edge. -/
theorem cycleGraph_adj_small {n : ℕ} (hn : 9 ≤ n) {u v : Fin n}
    (hu : u.val ≤ 6) (hv : v.val ≤ 6) :
    (cycleGraph n).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  rw [cycleGraph_adj']
  rcases lt_trichotomy u v with h | rfl | h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.sub_val_of_le h.le]
    have hh : u.val < v.val := h
    omega
  · rw [Fin.sub_val_of_le le_rfl]
    omega
  · rw [Fin.sub_val_of_le h.le, Fin.coe_sub_iff_lt.mpr h]
    have hh : v.val < u.val := h
    omega

/-- The two paths occupy indices `0,1,2` and `4,5,6`. -/
def twoP3ToCycle {n : ℕ} (hn : 9 ≤ n) : Fin 3 ⊕ Fin 3 → Fin n
  | Sum.inl a => ⟨a.val, by omega⟩
  | Sum.inr a => ⟨4 + a.val, by omega⟩

theorem twoP3ToCycle_injective {n : ℕ} (hn : 9 ≤ n) :
    Function.Injective (twoP3ToCycle hn) := by
  rintro (a | a) (b | b) h
  all_goals have hh := congrArg Fin.val h
  all_goals simp only [twoP3ToCycle] at hh
  · exact congrArg Sum.inl (Fin.ext hh)
  · have ha := a.isLt
    omega
  · have hb := b.isLt
    omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem twoP3ToCycle_adj {n : ℕ} (hn : 9 ≤ n) (u v : Fin 3 ⊕ Fin 3) :
    (cycleGraph n).Adj (twoP3ToCycle hn u) (twoP3ToCycle hn v) ↔ twoP3.Adj u v := by
  rw [cycleGraph_adj_small hn]
  · rcases u with a | a <;> rcases v with b | b
    all_goals have ha := a.isLt
    all_goals have hb := b.isLt
    all_goals simp only [twoP3ToCycle, twoP3, SimpleGraph.sum, P3,
      SimpleGraph.fromRel_adj, Fin.ext_iff]
    all_goals simp only [Bool.false_eq_true, ne_eq, Fin.ext_iff]
    all_goals constructor <;> intro h <;> first | contradiction | omega
  · cases u with
    | inl a => simp only [twoP3ToCycle]; omega
    | inr a => simp only [twoP3ToCycle]; omega
  · cases v with
    | inl a => simp only [twoP3ToCycle]; omega
    | inr a => simp only [twoP3ToCycle]; omega

/-- Two disjoint induced three-vertex paths occur in every cycle of length at
least nine. -/
def twoP3EmbeddingCycle {n : ℕ} (hn : 9 ≤ n) : twoP3 ↪g cycleGraph n where
  toFun := twoP3ToCycle hn
  inj' := twoP3ToCycle_injective hn
  map_rel_iff' := twoP3ToCycle_adj hn _ _

/-- Every antihole of length at least nine contains the forbidden graph. -/
def forbiddenEmbeddingAntihole {n : ℕ} (hn : 9 ≤ n) :
    forbidden ↪g (cycleGraph n)ᶜ :=
  SimpleGraph.Embedding.complEquiv (twoP3EmbeddingCycle hn)

/-- Multiplication by two modulo five identifies the five-antihole with the
five-cycle; multiplication by three is its inverse. -/
def cycleFiveComplementIso : (cycleGraph 5)ᶜ ≃g cycleGraph 5 where
  toFun v := 2 * v
  invFun v := 3 * v
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

/-- An admissible graph has no induced antihole of length at least nine. -/
theorem Admissible.no_long_antihole {G : SimpleGraph α} (hG : Admissible G)
    {n : ℕ} (hn : 9 ≤ n) : ¬Nonempty ((cycleGraph n)ᶜ ↪g G) := by
  rintro ⟨f⟩
  exact hG.1 ⟨f.comp (forbiddenEmbeddingAntihole hn)⟩

/-- With the seven-antihole also excluded, an admissible graph has neither
odd holes nor odd antiholes. This is the elementary reduction used before
applying a perfect-graph theorem. -/
theorem Admissible.compl_oddHoleFree_of_no_antiC7 {G : SimpleGraph α}
    (hG : Admissible G) (h7 : ¬Nonempty (antiC7 ↪g G)) : OddHoleFree Gᶜ := by
  rintro n hn ho ⟨f⟩
  have e : (cycleGraph n)ᶜ ↪g G := by
    simpa only [compl_compl] using SimpleGraph.Embedding.complEquiv f
  have hcases : n = 5 ∨ n = 7 ∨ 9 ≤ n := by
    have hp := Nat.odd_iff.mp ho
    omega
  rcases hcases with rfl | rfl | hlarge
  · exact hG.2 5 (by decide) (by decide)
      ⟨e.comp cycleFiveComplementIso.symm.toEmbedding⟩
  · exact h7 ⟨e⟩
  · exact hG.no_long_antihole hlarge ⟨e⟩

end TwoP3
