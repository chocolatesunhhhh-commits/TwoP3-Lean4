import TwoP3Formal.Kempe
import TwoP3Formal.Forbidden

/-! Odd-hole exclusion and the parity of induced paths. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem cycleGraph_adj_nat {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) := by
  rw [cycleGraph_adj']
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.sub_val_of_le h.le]
    have hh : i.val < j.val := h
    have hi := i.isLt
    have hj := j.isLt
    omega
  · rw [Fin.sub_val_of_le le_rfl]
    have hi := i.isLt
    omega
  · rw [Fin.sub_val_of_le h.le, Fin.coe_sub_iff_lt.mpr h]
    have hh : j.val < i.val := h
    have hi := i.isLt
    have hj := j.isLt
    omega

theorem InducedWalk.adj_iff {u v : V} {p : G.Walk u v}
    (hp : InducedWalk p) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  constructor
  · exact hp.2 i j hi hj
  · rintro (h | h)
    · subst j
      exact p.adj_getVert_succ (by omega)
    · subst i
      exact (p.adj_getVert_succ (by omega)).symm

def closePathVertex {u v : V} (p : G.Walk u v) (w : V)
    (i : Fin (p.length + 2)) : V :=
  if i.val ≤ p.length then p.getVert i.val else w

/-- Closing an induced path through an external vertex adjacent exactly to
its ends constructs an actual induced cycle embedding. -/
def closePathEmbedding {u v : V} (p : G.Walk u v)
    (hp : InducedWalk p) (hn : 2 ≤ p.length) (w : V)
    (hw : w ∉ p.support) (hwu : G.Adj w u) (hwv : G.Adj w v)
    (hmiss : ∀ i, 0 < i → i < p.length → ¬G.Adj w (p.getVert i)) :
    cycleGraph (p.length + 2) ↪g G := by
  have hget : ∀ i, p.getVert i ≠ w := by
    intro i hi
    exact hw (hi ▸ p.getVert_mem_support i)
  have hends : ∀ i, i ≤ p.length →
      (G.Adj w (p.getVert i) ↔ i = 0 ∨ i = p.length) := by
    intro i hi
    constructor
    · intro hadj
      by_contra h
      exact hmiss i (by omega) (by omega) hadj
    · rintro (rfl | rfl)
      · simpa using hwu
      · simpa using hwv
  refine { toFun := closePathVertex p w, inj' := ?_, map_rel_iff' := ?_ }
  · intro i j hij
    change (if i.val ≤ p.length then p.getVert i.val else w) =
      (if j.val ≤ p.length then p.getVert j.val else w) at hij
    by_cases hi : i.val ≤ p.length <;> by_cases hj : j.val ≤ p.length
    · simp only [hi, hj, if_true] at hij
      exact Fin.ext (hp.1.getVert_injOn hi hj hij)
    · simp only [hi, hj, if_true, if_false] at hij
      exact False.elim (hget i.val hij)
    · simp only [hi, hj, if_true, if_false] at hij
      exact False.elim (hget j.val hij.symm)
    · apply Fin.ext
      have hi' := i.isLt
      have hj' := j.isLt
      omega
  · intro i j
    rw [cycleGraph_adj_nat (by omega)]
    change G.Adj (if i.val ≤ p.length then p.getVert i.val else w)
      (if j.val ≤ p.length then p.getVert j.val else w) ↔ _
    have hi' := i.isLt
    have hj' := j.isLt
    by_cases hi : i.val ≤ p.length <;> by_cases hj : j.val ≤ p.length
    · simp only [hi, hj, if_true, hp.adj_iff hi hj]
      omega
    · simp only [hi, hj, if_true, if_false]
      rw [G.adj_comm, hends i.val hi]
      omega
    · simp only [hi, hj, if_true, if_false, hends j.val hj]
      omega
    · simp only [hi, hj, if_false]
      constructor
      · intro h
        exact False.elim (G.loopless w h)
      · intro h
        have hi'' : i.val = p.length + 1 := by omega
        have hj'' : j.val = p.length + 1 := by omega
        omega

/-- The common-neighbor parity argument used repeatedly in Section 6.
Distinctness of the endpoints is unnecessary; a zero-length path is even. -/
theorem OddHoleFree.even_of_external_common_neighbor
    (hG : OddHoleFree G) {u v : V} (p : G.Walk u v)
    (hp : InducedWalk p) (huv : ¬G.Adj u v) (w : V)
    (hw : w ∉ p.support) (hwu : G.Adj w u) (hwv : G.Adj w v)
    (hmiss : ∀ i, 0 < i → i < p.length → ¬G.Adj w (p.getVert i)) :
    Even p.length := by
  by_contra heven
  have hodd : Odd p.length := Nat.not_even_iff_odd.mp heven
  have hn1 : p.length ≠ 1 := by
    intro hlen
    have hh := p.adj_getVert_succ (i := 0) (by omega)
    apply huv
    simpa only [show 0 + 1 = p.length by omega,
      SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] using hh
  have hn : 3 ≤ p.length := by
    obtain ⟨k, hk⟩ := hodd
    omega
  exact hG (p.length + 2) (by omega) (hodd.add_even (by decide))
    ⟨closePathEmbedding p hp (by omega) w hw hwu hwv hmiss⟩

theorem InducedWalk.reverse {u v : V} {p : G.Walk u v}
    (hp : InducedWalk p) : InducedWalk p.reverse := by
  refine ⟨hp.1.reverse, ?_⟩
  intro i j hi hj hij
  simp only [SimpleGraph.Walk.length_reverse] at hi hj
  simp only [SimpleGraph.Walk.getVert_reverse] at hij
  have hh := hp.2 (p.length - i) (p.length - j) (by omega) (by omega) hij
  omega

/-- Adjoining one new endpoint preserves inducedness when it has no other
neighbor on the path. -/
theorem InducedWalk.cons {u v w : V} {p : G.Walk u v}
    (hp : InducedWalk p) (hwu : G.Adj w u) (hw : w ∉ p.support)
    (hmiss : ∀ i, 0 < i → i ≤ p.length → ¬G.Adj w (p.getVert i)) :
    InducedWalk (p.cons hwu) := by
  refine ⟨(SimpleGraph.Walk.cons_isPath_iff hwu p).mpr ⟨hp.1, hw⟩, ?_⟩
  intro i j hi hj hij
  simp only [SimpleGraph.Walk.length_cons] at hi hj
  cases i with
  | zero =>
    cases j with
    | zero => exact False.elim (G.loopless w hij)
    | succ j =>
      have hj0 : j = 0 := by
        by_contra hh
        exact hmiss j (by omega) (by omega) hij
      subst j
      exact Or.inl rfl
  | succ i =>
    cases j with
    | zero =>
      have hi0 : i = 0 := by
        by_contra hh
        exact hmiss i (by omega) (by omega) hij.symm
      subst i
      exact Or.inr rfl
    | succ j =>
      have hh := hp.2 i j (by omega) (by omega) hij
      omega

/-- An external induced path of length three forces the opposite parity
from an external common neighbor. This is used in the T11 attachment proof. -/
theorem OddHoleFree.odd_of_external_three_edge_closure
    (hG : OddHoleFree G) {u v : V} (p : G.Walk u v)
    (hp : InducedWalk p) (d e : V)
    (hd : d ∉ p.support) (he : e ∉ p.support)
    (hud : G.Adj u d) (hde : G.Adj d e) (hev : G.Adj e v)
    (hue : ¬G.Adj u e) (hdv : ¬G.Adj d v)
    (hmiss_d : ∀ i, 0 < i → i < p.length → ¬G.Adj d (p.getVert i))
    (hmiss_e : ∀ i, 0 < i → i < p.length → ¬G.Adj e (p.getVert i)) :
    Odd p.length := by
  let q := p.reverse.cons hev
  have hq : InducedWalk q := by
    apply hp.reverse.cons hev (by simpa using he)
    intro i hi0 hil
    simp only [SimpleGraph.Walk.length_reverse] at hil
    simp only [SimpleGraph.Walk.getVert_reverse]
    by_cases hz : p.length - i = 0
    · simp only [hz, SimpleGraph.Walk.getVert_zero]
      exact fun h => hue h.symm
    · exact hmiss_e (p.length - i) (by omega) (by omega)
  have hdq : d ∉ q.support := by
    simpa [q, hde.ne] using hd
  have hmiss_q : ∀ i, 0 < i → i < q.length → ¬G.Adj d (q.getVert i) := by
    intro i hi0 hil
    simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse] at hil
    change ¬G.Adj d ((p.reverse.cons hev).getVert i)
    rw [SimpleGraph.Walk.getVert_cons _ _ (by omega), SimpleGraph.Walk.getVert_reverse]
    by_cases hi1 : i = 1
    · simp only [hi1, Nat.sub_self, Nat.sub_zero, SimpleGraph.Walk.getVert_length]
      exact hdv
    · exact hmiss_d (p.length - (i - 1)) (by omega) (by omega)
  have hpar := hG.even_of_external_common_neighbor q hq
    (fun h => hue h.symm) d hdq hde hud.symm hmiss_q
  have heven : Even (p.length + 1) := by simpa [q] using hpar
  obtain ⟨k, hk⟩ := heven
  exact ⟨k - 1, by omega⟩

end TwoP3
