import TwoP3Formal.PathParity

/-! Parity of an arbitrary induced path with two external endpoint attachments. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

private theorem induced_cons_of_support {u v w : V} {q : G.Walk u v}
    (hq : InducedWalk q) (hwu : G.Adj w u) (hw : w ∉ q.support)
    (hm : ∀ z ∈ q.support, z ≠ u → ¬G.Adj w z) : InducedWalk (q.cons hwu) := by
  apply hq.cons hwu hw
  intro i hi0 hil
  apply hm _ (q.getVert_mem_support i)
  intro h
  have hh := hq.1.getVert_injOn hil (show 0 ≤ q.length by omega)
    (by simpa only [SimpleGraph.Walk.getVert_zero] using h)
  omega

structure EndAttachments {u v : V} (q : G.Walk u v) (a b : V) : Prop where
  left_outside : a ∉ q.support
  right_outside : b ∉ q.support
  left_edge : G.Adj a u
  right_edge : G.Adj b v
  left_miss : ∀ z ∈ q.support, z ≠ u → ¬G.Adj a z
  right_miss : ∀ z ∈ q.support, z ≠ v → ¬G.Adj b z

namespace EndAttachments
variable {u v a b : V} {q : G.Walk u v}

def extended (h : EndAttachments q a b) : G.Walk a b :=
  (q.reverse.cons h.right_edge).reverse.cons h.left_edge

@[simp] theorem extended_length (h : EndAttachments q a b) :
    h.extended.length = q.length + 2 := by
  simp [extended, Nat.add_assoc]

theorem extended_support (h : EndAttachments q a b) (z : V) :
    z ∈ h.extended.support ↔ z = a ∨ z = b ∨ z ∈ q.support := by
  simp only [extended, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_reverse,
    List.mem_cons, List.mem_reverse]

theorem extended_induced (h : EndAttachments q a b) (hq : InducedWalk q)
    (hab : a ≠ b) (hn : ¬G.Adj a b) : InducedWalk h.extended := by
  have hp : InducedWalk (q.reverse.cons h.right_edge) := by
    apply induced_cons_of_support hq.reverse h.right_edge (by simpa using h.right_outside)
    intro z hz hzv
    exact h.right_miss z (by simpa using hz) hzv
  apply induced_cons_of_support hp.reverse h.left_edge
  · simpa only [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons,
      List.mem_reverse, List.mem_cons, not_or] using And.intro hab h.left_outside
  · intro z hz hzu haz
    have hz' : z = b ∨ z ∈ q.support := by
      simpa only [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons,
        List.mem_reverse, List.mem_cons] using hz
    exact hz'.elim (fun hzb => hn (hzb ▸ haz)) (fun hzq => h.left_miss z hzq hzu haz)

theorem extended_interior_miss (h : EndAttachments q a b) (hq : InducedWalk q)
    (hab : a ≠ b) (hn : ¬G.Adj a b) {c : V}
    (hm : ∀ z ∈ q.support, ¬G.Adj c z) :
    ∀ i, 0 < i → i < h.extended.length → ¬G.Adj c (h.extended.getVert i) := by
  have hp := h.extended_induced hq hab hn
  intro i hi0 hil hci
  rcases (h.extended_support _).mp (h.extended.getVert_mem_support i) with hia | hib | hiq
  · have hh := hp.1.getVert_injOn hil.le (show 0 ≤ h.extended.length by omega)
      (by simpa only [SimpleGraph.Walk.getVert_zero] using hia)
    omega
  · have hh := hp.1.getVert_injOn hil.le (show h.extended.length ≤ h.extended.length from le_rfl)
      (by simpa only [SimpleGraph.Walk.getVert_length] using hib)
    omega
  · exact hm _ hiq hci

theorem even_of_common_neighbor (h : EndAttachments q a b) (hq : InducedWalk q)
    (hG : OddHoleFree G) (hab : a ≠ b) (hn : ¬G.Adj a b)
    (c : V) (hc : c ∉ q.support) (hca : G.Adj c a) (hcb : G.Adj c b)
    (hm : ∀ z ∈ q.support, ¬G.Adj c z) : Even q.length := by
  have hcp : c ∉ h.extended.support := by
    rw [h.extended_support]
    exact fun hh => hh.elim hca.ne (fun hh => hh.elim hcb.ne hc)
  have heven := hG.even_of_external_common_neighbor h.extended
    (h.extended_induced hq hab hn) hn c hcp hca hcb
    (h.extended_interior_miss hq hab hn hm)
  rw [h.extended_length] at heven
  obtain ⟨k, hk⟩ := heven
  exact ⟨k - 1, by omega⟩

theorem odd_of_three_edge_closure (h : EndAttachments q a b) (hq : InducedWalk q)
    (hG : OddHoleFree G) (hab : a ≠ b) (hn : ¬G.Adj a b)
    (d e : V) (hd : d ∉ q.support) (he : e ∉ q.support)
    (hda : d ≠ a) (hdb : d ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (had : G.Adj a d) (hde : G.Adj d e) (heb' : G.Adj e b)
    (hae : ¬G.Adj a e) (hdb' : ¬G.Adj d b)
    (hmd : ∀ z ∈ q.support, ¬G.Adj d z) (hme : ∀ z ∈ q.support, ¬G.Adj e z) :
    Odd q.length := by
  have hdp : d ∉ h.extended.support := by
    rw [h.extended_support]
    exact fun hh => hh.elim hda (fun hh => hh.elim hdb hd)
  have hep : e ∉ h.extended.support := by
    rw [h.extended_support]
    exact fun hh => hh.elim hea (fun hh => hh.elim heb he)
  have hodd := hG.odd_of_external_three_edge_closure h.extended
    (h.extended_induced hq hab hn) d e hdp hep had hde heb' hae hdb'
    (h.extended_interior_miss hq hab hn hmd) (h.extended_interior_miss hq hab hn hme)
  rw [h.extended_length] at hodd
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k - 1, by omega⟩

/-- An edge between the attachments would close a positive even path to an odd hole. -/
theorem nonadjacent_of_even (h : EndAttachments q a b) (hq : InducedWalk q)
    (hG : OddHoleFree G) (heven : Even q.length) (hpos : 0 < q.length) : ¬G.Adj a b := by
  intro hab
  have huv : u ≠ v := by
    intro huv
    have hh := hq.1.getVert_injOn (show 0 ≤ q.length by omega) (show q.length ≤ q.length from le_rfl)
      (by simpa only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] using huv)
    omega
  let p := q.cons h.left_edge
  have hp : InducedWalk p := induced_cons_of_support hq h.left_edge h.left_outside h.left_miss
  have hbp : b ∉ p.support := by
    simpa only [p, SimpleGraph.Walk.support_cons, List.mem_cons, not_or] using
      And.intro hab.ne.symm h.right_outside
  have hav : ¬G.Adj a v := h.left_miss v q.end_mem_support huv.symm
  have hmiss : ∀ i, 0 < i → i < p.length → ¬G.Adj b (p.getVert i) := by
    intro i hi0 hil hbi
    have hia : p.getVert i ≠ a := by
      intro hia
      have hh := hp.1.getVert_injOn hil.le (show 0 ≤ p.length by omega)
        (by simpa only [SimpleGraph.Walk.getVert_zero] using hia)
      omega
    have hiv : p.getVert i ≠ v := by
      intro hiv
      have hh := hp.1.getVert_injOn hil.le (show p.length ≤ p.length from le_rfl)
        (by simpa only [SimpleGraph.Walk.getVert_length] using hiv)
      omega
    have hiq : p.getVert i ∈ q.support := by
      have hm := p.getVert_mem_support i
      simp only [p, SimpleGraph.Walk.support_cons, List.mem_cons] at hm
      exact hm.resolve_left hia
    exact h.right_miss _ hiq hiv hbi
  have hpar := hG.even_of_external_common_neighbor p hp hav b hbp hab.symm h.right_edge hmiss
  have hlen : p.length = q.length + 1 := rfl
  rw [hlen] at hpar
  obtain ⟨k, hk⟩ := hpar
  have ho : Odd q.length := ⟨k - 1, by omega⟩
  exact (Nat.not_even_iff_odd.mpr ho) heven

end EndAttachments
end TwoP3
