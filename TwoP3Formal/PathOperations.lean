import TwoP3Formal.PathParity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Concatenation remains induced when the two open sides are disjoint
and anticomplete. -/
theorem InducedWalk.append {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : InducedWalk p) (hq : InducedWalk q)
    (hsep : ∀ i j, i < p.length → 0 < j → j ≤ q.length →
      p.getVert i ≠ q.getVert j ∧ ¬G.Adj (p.getVert i) (q.getVert j)) :
    InducedWalk (p.append q) := by
  have hn (i j : ℕ) (hi : i < p.length) (hj : j ≤ q.length) :
      p.getVert i ≠ q.getVert j := by
    by_cases hj0 : j = 0
    · subst j
      intro he
      have hh := hp.1.getVert_injOn hi.le (show p.length ≤ p.length from le_rfl)
        (show p.getVert i = p.getVert p.length by simpa using he)
      omega
    · exact (hsep i j hi (by omega) hj).1
  have hc (i j : ℕ) (hi : i < p.length) (hj : j ≤ q.length)
      (he : G.Adj (p.getVert i) (q.getVert j)) : i + 1 = p.length ∧ j = 0 := by
    by_cases hj0 : j = 0
    · subst j
      have hh := hp.2 i p.length hi.le le_rfl (by simpa using he)
      omega
    · exact False.elim ((hsep i j hi (by omega) hj).2 he)
  refine ⟨(SimpleGraph.Walk.IsPath.getVert_injOn_iff _).mp ?_, ?_⟩
  · intro i hi j hj he
    simp only [Set.mem_setOf_eq, SimpleGraph.Walk.length_append] at hi hj
    simp only [SimpleGraph.Walk.getVert_append] at he
    by_cases hi' : i < p.length <;> by_cases hj' : j < p.length
    · simp only [hi', hj', if_true] at he
      exact hp.1.getVert_injOn hi'.le hj'.le he
    · simp only [hi', hj', if_true, if_false] at he
      exact False.elim (hn i (j - p.length) hi' (by omega) he)
    · simp only [hi', hj', if_true, if_false] at he
      exact False.elim (hn j (i - p.length) hj' (by omega) he.symm)
    · simp only [hi', hj', if_false] at he
      have hh := hq.1.getVert_injOn (show i-p.length ≤ q.length by omega)
        (show j-p.length ≤ q.length by omega) he
      omega
  · intro i j hi hj he
    simp only [SimpleGraph.Walk.length_append] at hi hj
    simp only [SimpleGraph.Walk.getVert_append] at he
    by_cases hi' : i < p.length <;> by_cases hj' : j < p.length
    · simp only [hi', hj', if_true] at he
      exact hp.2 i j hi'.le hj'.le he
    · simp only [hi', hj', if_true, if_false] at he
      have hh := hc i (j-p.length) hi' (by omega) he
      omega
    · simp only [hi', hj', if_true, if_false] at he
      have hh := hc j (i-p.length) hj' (by omega) he.symm
      omega
    · simp only [hi', hj', if_false] at he
      have hh := hq.2 (i-p.length) (j-p.length) (by omega) (by omega) he
      omega

theorem InducedWalk.reverse_append {u v w : V} {p : G.Walk u v} {q : G.Walk u w}
    (hp : InducedWalk p) (hq : InducedWalk q)
    (hsep : ∀ i j, 0 < i → i ≤ p.length → 0 < j → j ≤ q.length →
      p.getVert i ≠ q.getVert j ∧ ¬G.Adj (p.getVert i) (q.getVert j)) :
    InducedWalk (p.reverse.append q) := by
  apply hp.reverse.append hq
  intro i j hi hj0 hjl
  simp only [SimpleGraph.Walk.length_reverse] at hi
  simp only [SimpleGraph.Walk.getVert_reverse]
  exact hsep (p.length-i) j (by omega) (by omega) hj0 hjl

/-- All vertices after the first vertex of a walk. -/
def tailRegion {u v : V} (p : G.Walk u v) : Set V :=
  {x | ∃ k, 0 < k ∧ k ≤ p.length ∧ p.getVert k = x}

theorem tailRegion_connected {u v : V} (p : G.Walk u v) (hpos : 0 < p.length) :
    (G.induce (tailRegion p)).Connected := by
  cases p with
  | nil => simp at hpos
  | cons h q =>
    have he : tailRegion (q.cons h) = {x | x ∈ q.support} := by
      ext x
      constructor
      · rintro ⟨k, hk0, hkl, hkx⟩
        refine SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr ⟨k-1, ?_, ?_⟩
        · rwa [SimpleGraph.Walk.getVert_cons _ _ (by omega)] at hkx
        · simp only [SimpleGraph.Walk.length_cons] at hkl
          omega
      · intro hx
        obtain ⟨k, hkx, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
        exact ⟨k+1, by omega, by simpa using Nat.add_le_add_right hkl 1,
          by simpa using hkx⟩
    rw [he]
    exact q.connected_induce_support

end TwoP3
