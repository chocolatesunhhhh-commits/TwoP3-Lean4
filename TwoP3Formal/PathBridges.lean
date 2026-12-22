import TwoP3Formal.PathOperations

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem InducedWalk.append_of_support {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : InducedWalk p) (hq : InducedWalk q)
    (hsep : ∀ x ∈ p.support, x ≠ v → ∀ y ∈ q.support, y ≠ v →
      x ≠ y ∧ ¬G.Adj x y) : InducedWalk (p.append q) := by
  apply hp.append hq
  intro i j hi hj0 hjl
  refine hsep _ (p.getVert_mem_support i) ?_ _ (q.getVert_mem_support j) ?_
  · intro he
    have hh := hp.1.getVert_injOn hi.le (show p.length ≤ p.length from le_rfl)
      (show p.getVert i = p.getVert p.length by simpa using he)
    omega
  · intro he
    have hh := hq.1.getVert_injOn hjl (show 0 ≤ q.length from Nat.zero_le _)
      (show q.getVert j=q.getVert 0 by simpa using he)
    omega

/-- Two disjoint induced paths joined at their last vertices through two
new adjacent vertices form an induced path, under the stated nonedges. -/
theorem induced_three_edge_bridge {u s v t : V} (p : G.Walk u s) (q : G.Walk v t)
    (hp : InducedWalk p) (hq : InducedWalk q) (a b : V)
    (hsa : G.Adj s a) (hab : G.Adj a b) (hbt : G.Adj b t)
    (haP : a ∉ p.support) (haQ : a ∉ q.support)
    (hbP : b ∉ p.support) (hbQ : b ∉ q.support)
    (hAP : ∀ x ∈ p.support, x ≠ s → ¬G.Adj a x)
    (hAQ : ∀ x ∈ q.support, ¬G.Adj a x)
    (hBP : ∀ x ∈ p.support, ¬G.Adj b x)
    (hBQ : ∀ x ∈ q.support, x ≠ t → ¬G.Adj b x)
    (hsep : ∀ x ∈ p.support, ∀ y ∈ q.support, x ≠ y ∧ ¬G.Adj x y) :
    ∃ r : G.Walk u v, InducedWalk r ∧ r.length=p.length+q.length+3 ∧
      ∀ x ∈ r.support, x ∈ p.support ∨ x ∈ q.support ∨ x=a ∨ x=b := by
  let A := (p.reverse.cons hsa.symm).reverse
  have hA : InducedWalk A := by
    apply InducedWalk.reverse
    apply hp.reverse.cons hsa.symm (by simpa using haP)
    intro i hi0 hil
    rw [SimpleGraph.Walk.getVert_reverse]
    apply hAP _ (p.getVert_mem_support _)
    intro he
    have hi : i ≤ p.length := by simpa using hil
    have hh := hp.1.getVert_injOn (show p.length-i ≤ p.length by omega)
      (show p.length ≤ p.length from le_rfl)
      (show p.getVert (p.length-i)=p.getVert p.length by simpa using he)
    omega
  let B := q.reverse.cons hbt
  have hB : InducedWalk B := by
    apply hq.reverse.cons hbt (by simpa using hbQ)
    intro i hi0 hil
    rw [SimpleGraph.Walk.getVert_reverse]
    apply hBQ _ (q.getVert_mem_support _)
    intro he
    have hi : i ≤ q.length := by simpa using hil
    have hh := hq.1.getVert_injOn (show q.length-i ≤ q.length by omega)
      (show q.length ≤ q.length from le_rfl)
      (show q.getVert (q.length-i)=q.getVert q.length by simpa using he)
    omega
  let C := B.cons hab
  have hC : InducedWalk C := by
    apply hB.cons hab
    · simpa [B, hab.ne] using haQ
    · intro i hi0 hil
      change ¬G.Adj a ((q.reverse.cons hbt).getVert i)
      rw [SimpleGraph.Walk.getVert_cons _ _ (by omega), SimpleGraph.Walk.getVert_reverse]
      exact hAQ _ (q.getVert_mem_support _)
  have hR : InducedWalk (A.append C) := by
    apply hA.append_of_support hC
    intro x hx hxa y hy hya
    have hxP : x ∈ p.support := by
      have hx' : x ∈ p.support ∨ x=s := by simpa [A, hxa] using hx
      rcases hx' with hx' | rfl
      · exact hx'
      · exact p.end_mem_support
    have hy' : y=b ∨ y∈q.support := by
      simpa [C,B,hya] using hy
    rcases hy' with hyb | hyQ
    · subst y
      exact ⟨fun he => hbP (he ▸ hxP), fun h => hBP x hxP h.symm⟩
    · exact hsep x hxP y hyQ
  refine ⟨A.append C, hR, ?_, ?_⟩
  · simp only [A,C,B,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_cons]
    omega
  · intro x hx
    simp only [SimpleGraph.Walk.mem_support_append_iff,A,C,B,
      SimpleGraph.Walk.support_reverse,SimpleGraph.Walk.support_cons,
      List.mem_reverse,List.mem_cons] at hx
    tauto

end TwoP3
