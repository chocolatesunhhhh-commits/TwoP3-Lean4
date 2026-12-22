import TwoP3Formal.PathParityAssembly

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem InducedWalk.copy {u v u' v' : V} {p : G.Walk u v}
    (hp : InducedWalk p) (hu : u = u') (hv : v = v') : InducedWalk (p.copy hu hv) := by
  subst u'
  subst v'
  exact hp

def walkSegment {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j) :
    G.Walk (p.getVert i) (p.getVert j) :=
  ((p.take j).drop i).copy (walk_getVert_take p j i hij) rfl

@[simp] theorem walkSegment_length {u v : V} (p : G.Walk u v) (i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ p.length) : (walkSegment p i j hij).length = j - i := by
  simp only [walkSegment, SimpleGraph.Walk.length_copy, walk_length_drop, walk_length_take,
    Nat.min_eq_left hj]

theorem walkSegment_getVert {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j)
    (k : ℕ) (hk : k ≤ j - i) : (walkSegment p i j hij).getVert k = p.getVert (i + k) := by
  simp only [walkSegment, SimpleGraph.Walk.getVert_copy, walk_getVert_drop]
  exact walk_getVert_take p j (i + k) (by omega)

theorem InducedWalk.walkSegment {u v : V} {p : G.Walk u v} (hp : InducedWalk p)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) : InducedWalk (walkSegment p i j hij) := by
  exact ((hp.take j).drop i (by rw [walk_length_take, Nat.min_eq_left hj]; exact hij)).copy _ _

theorem walkSegment_support_subset {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j) :
    ∀ x ∈ (walkSegment p i j hij).support, x ∈ p.support := by
  intro x hx
  simp only [walkSegment, SimpleGraph.Walk.support_copy] at hx
  exact walk_support_take_subset p j x (walk_support_drop_subset (p.take j) i x hx)

end TwoP3
