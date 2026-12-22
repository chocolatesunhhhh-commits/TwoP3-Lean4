import TwoP3Formal.HeptagramAxioms

/-! The single core coloring used throughout the revised Section 6 proof. -/
namespace TwoP3
open SimpleGraph

/-- With zero-based bag indices, bag 0 has its own color and the pairs
(1,4), (2,5), (3,6) share the other three colors. -/
def corePalette : Fin 7 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3]

theorem corePalette_collision (i j : Fin 7) :
    corePalette i = corePalette j → i = j ∨ j = i + 3 ∨ i = j + 3 := by
  revert i j
  decide

theorem corePalette_opposite_match (i : Fin 7) (hi : i ≠ 0) :
    corePalette i = corePalette (i - 3) ∨ corePalette i = corePalette (i + 3) := by
  revert i
  decide

theorem corePalette_three_distinct (i : Fin 7) :
    corePalette i ≠ corePalette (i + 1) ∧
    corePalette (i + 1) ≠ corePalette (i + 2) ∧
    corePalette i ≠ corePalette (i + 2) := by
  revert i
  decide

theorem rotate_opposite_iff (a b s : Fin 7) :
    b - s = (a - s) + 3 ↔ b = a + 3 := by
  revert a b s
  decide

/-- Rotation transports the fixed coloring; it does not assign new colors
after the component has been chosen. -/
def FullHeptagram.coreColoring {V : Type*} {G : SimpleGraph V} {b : V → Fin 7}
    (h : FullHeptagram G b) (s : Fin 7) : G.Coloring (Fin 4) := by
  refine SimpleGraph.Coloring.mk (fun v => corePalette (b v - s)) ?_
  intro u v huv heq
  rcases corePalette_collision (b u - s) (b v - s) heq with he | he | he
  · have hb : b u = b v := sub_left_injective he
    exact h.same_bag_nonadjacent u v hb huv
  · have hb : b v = b u + 3 := (rotate_opposite_iff (b u) (b v) s).mp he
    exact h.opposite_nonadjacent u v hb huv
  · have hb : b u = b v + 3 := (rotate_opposite_iff (b v) (b u) s).mp he
    exact h.opposite_nonadjacent v u hb huv.symm

/-- Every occurring type, after choosing an absent type s, shares the color
of one of its opposite bags. -/
theorem rotatedPalette_opposite_match (s i : Fin 7) (hi : i ≠ s) :
    corePalette (i - s) = corePalette (i - 3 - s) ∨
      corePalette (i - s) = corePalette (i + 3 - s) := by
  have hzero : i - s ≠ 0 := sub_ne_zero.mpr hi
  have hh := corePalette_opposite_match (i - s) hzero
  simpa only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hh

end TwoP3
