import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Tactic

/-! Finite graphs and a CONDITIONAL final induction. The structural input is
an explicit hypothesis, not a proved result or an axiom. -/
namespace TwoP3

structure FinGraph where
  order : ℕ
  graph : SimpleGraph (Fin order)

namespace FinGraph

noncomputable def chi (G : FinGraph) : ℕ := G.graph.chromaticNumber.toNat
noncomputable def omega (G : FinGraph) : ℕ := G.graph.cliqueNum

theorem chromaticNumber_ne_top (G : FinGraph) : G.graph.chromaticNumber ≠ ⊤ :=
  SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
    ⟨G.order, by simpa using G.graph.colorable_of_fintype⟩

theorem coe_chi (G : FinGraph) : (G.chi : ℕ∞) = G.graph.chromaticNumber :=
  ENat.coe_toNat G.chromaticNumber_ne_top

theorem chi_mono {H G : FinGraph} (e : H.graph ↪g G.graph) : H.chi ≤ G.chi :=
  ENat.toNat_le_toNat (SimpleGraph.chromaticNumber_mono_of_embedding e)
    G.chromaticNumber_ne_top

theorem omega_mono {H G : FinGraph} (e : H.graph ↪g G.graph) : H.omega ≤ G.omega := by
  classical
  obtain ⟨s, hs⟩ := H.graph.exists_isNClique_cliqueNum
  have hmap : G.graph.IsClique (s.map e.toEmbedding) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact e.map_adj_iff.mpr (hs.isClique ha hb (fun hab => hxy (congrArg e hab)))
  have hcard := hmap.card_le_cliqueNum
  simpa [omega, Finset.card_map, hs.card_eq] using hcard

/-- Data supplied by a compliant separation for the final induction.
Both sides are proper induced subgraphs. The chromatic maximum equality is an
explicit field, not a conclusion drawn from an arbitrary vertex partition. -/
structure Split (G : FinGraph) where
  left : FinGraph
  right : FinGraph
  left_smaller : left.order < G.order
  right_smaller : right.order < G.order
  left_embedding : left.graph ↪g G.graph
  right_embedding : right.graph ↪g G.graph
  chi_eq : G.chi = max left.chi right.chi

/-- Conditional strong induction for Theorem 1.3. `rootCase` is an unproved,
explicit hypothesis. `E G r` is an induced extremal witness at parameter `r`. -/
theorem bound_and_equality_of_root_cases
    (A : FinGraph → Prop) (E : FinGraph → ℕ → Prop)
    (hereditary : ∀ {H G : FinGraph}, (H.graph ↪g G.graph) → A G → A H)
    (witness_mono : ∀ {H G : FinGraph} {r : ℕ},
      (H.graph ↪g G.graph) → E H r → E G r)
    (witnessLowerBound : ∀ G, E G G.omega → G.omega + 1 ≤ G.chi)
    (rootCase : ∀ G, A G → G.chi ≤ G.omega ∨
      (G.chi ≤ G.omega + 1 ∧ E G G.omega) ∨ Nonempty (Split G)) :
    ∀ G, A G → G.chi ≤ G.omega + 1 ∧
      (G.chi = G.omega + 1 ↔ E G G.omega) := by
  suffices h : ∀ n, ∀ G : FinGraph, G.order = n → A G →
      G.chi ≤ G.omega + 1 ∧ (G.chi = G.omega + 1 ↔ E G G.omega) by
    intro G hG
    exact h G.order G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hn hG
    have close (hb : G.chi ≤ G.omega + 1)
        (hf : G.chi = G.omega + 1 → E G G.omega) :
        G.chi ≤ G.omega + 1 ∧ (G.chi = G.omega + 1 ↔ E G G.omega) := by
      exact ⟨hb, hf, fun he => Nat.le_antisymm hb (witnessLowerBound G he)⟩
    rcases rootCase G hG with hperfect | hbasic | ⟨s⟩
    · apply close (by omega)
      intro heq
      omega
    · exact close hbasic.1 (fun _ => hbasic.2)
    · obtain ⟨s⟩ := s
      have hleft := ih s.left.order (hn ▸ s.left_smaller) s.left rfl
          (hereditary s.left_embedding hG)
      have hright := ih s.right.order (hn ▸ s.right_smaller) s.right rfl
          (hereditary s.right_embedding hG)
      have wleft := omega_mono s.left_embedding
      have wright := omega_mono s.right_embedding
      have hb : G.chi ≤ G.omega + 1 := by
        rw [s.chi_eq]
        exact max_le (by omega) (by omega)
      apply close hb
      intro heq
      rcases le_total s.left.chi s.right.chi with hle | hle
      · have hside : s.right.chi = G.omega + 1 := by
          simpa [s.chi_eq, max_eq_right hle] using heq
        have hw : s.right.omega = G.omega := by omega
        have he : E s.right s.right.omega := hright.2.mp (by omega)
        rw [hw] at he
        exact witness_mono s.right_embedding he
      · have hside : s.left.chi = G.omega + 1 := by
          simpa [s.chi_eq, max_eq_left hle] using heq
        have hw : s.left.omega = G.omega := by omega
        have he : E s.left s.left.omega := hleft.2.mp (by omega)
        rw [hw] at he
        exact witness_mono s.left_embedding he

end FinGraph
end TwoP3
