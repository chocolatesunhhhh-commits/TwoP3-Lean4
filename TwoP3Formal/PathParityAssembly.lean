import TwoP3Formal.PathObstructionWalks

/-! Splitting actual induced paths at a marked set preserves binary parity. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Shortening inside the support of a walk gives an ambient induced path. -/
theorem induced_path_in_support {u v : V} (q : G.Walk u v) :
    ∃ p : G.Walk u v, InducedWalk p ∧ ∀ x ∈ p.support, x ∈ q.support := by
  let R : Set V := {x | x ∈ q.support}
  let u' : R := ⟨u, q.start_mem_support⟩
  let v' : R := ⟨v, q.end_mem_support⟩
  have hr : (G.induce R).Reachable u' v' := q.connected_induce_support u' v'
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  let s := p.map (SimpleGraph.Embedding.induce R).toHom
  refine ⟨s, (inducedWalk_of_length_eq_dist p hp).map (SimpleGraph.Embedding.induce R), ?_⟩
  intro x hx
  obtain ⟨k, hk, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  have hm : s.getVert k ∈ R := by simpa [s] using (p.getVert k).property
  exact hk ▸ hm

theorem walk_support_take_subset {u v : V} (p : G.Walk u v) (n : ℕ) :
    ∀ x ∈ (p.take n).support, x ∈ p.support := by
  intro x hx
  obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  rw [walk_length_take] at hkl
  rw [walk_getVert_take p n k (by omega)] at hk
  exact hk ▸ p.getVert_mem_support k

theorem walk_support_drop_subset {u v : V} (p : G.Walk u v) (n : ℕ) :
    ∀ x ∈ (p.drop n).support, x ∈ p.support := by
  intro x hx
  obtain ⟨k, hk, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  rw [walk_getVert_drop] at hk
  exact hk ▸ p.getVert_mem_support (n + k)

/-- Local parity on a marked set propagates along every induced path with
the specified support. The interior of the full path may meet the marked set. -/
theorem induced_path_parity_of_local {R S : Set V} {label : V → Bool}
    (hlocal : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ p : G.Walk u v,
      InducedWalk p → (∀ x ∈ p.support, x ∈ R) → InteriorOutside p S →
        (Even p.length ↔ label u = label v))
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (p : G.Walk u v)
    (hp : InducedWalk p) (hpR : ∀ x ∈ p.support, x ∈ R) :
    Even p.length ↔ label u = label v := by
  have aux : ∀ n : ℕ, ∀ ⦃x y : V⦄ (q : G.Walk x y), q.length = n →
      x ∈ S → y ∈ S → InducedWalk q → (∀ z ∈ q.support, z ∈ R) →
      (Even q.length ↔ label x = label y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y q hqn hx hy hq hqR
      by_cases hint : ∃ k, 0 < k ∧ k < q.length ∧ q.getVert k ∈ S
      · obtain ⟨k, hk0, hkl, hkS⟩ := hint
        have hleft : (q.take k).length < n := by
          rw [walk_length_take, Nat.min_eq_left hkl.le]
          omega
        have hright : (q.drop k).length < n := by rw [walk_length_drop]; omega
        have hl := ih _ hleft (q.take k) rfl hx hkS (hq.take k)
          (fun z hz => hqR z (walk_support_take_subset q k z hz))
        have hr := ih _ hright (q.drop k) rfl hkS hy (hq.drop k hkl.le)
          (fun z hz => hqR z (walk_support_drop_subset q k z hz))
        have hsum : q.length = (q.take k).length + (q.drop k).length := by
          rw [walk_length_take, walk_length_drop, Nat.min_eq_left hkl.le]
          omega
        calc
          Even q.length ↔ Even ((q.take k).length + (q.drop k).length) := by rw [← hsum]
          _ ↔ ((label x = label (q.getVert k)) ↔ (label (q.getVert k) = label y)) := by
            rw [Nat.even_add, hl, hr]
          _ ↔ label x = label y := by
            cases label x <;> cases label (q.getVert k) <;> cases label y <;> decide
      · exact hlocal hx hy q hq hqR (fun k hk0 hkl hkS => hint ⟨k, hk0, hkl, hkS⟩)
  exact aux p.length p rfl hu hv hp hpR

end TwoP3
