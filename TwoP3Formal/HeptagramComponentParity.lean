import TwoP3Formal.CutsetParity
import TwoP3Formal.HeptagramAttachments

/-!
# Parity for components attached to a heptagram

The consecutive-neighbor theorem is the proof of manuscript Lemma n7.2 once
the neighborhood confinement conclusion of Lemma 6.4 is available. It uses
the full heptagram axioms on the actual induced core, connectedness of the
outside region, and odd-hole exclusion in the ambient graph.
-/

namespace TwoP3
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem not_mem_support_of_interior_in {D W : Set V}
    (hDW : D ⊆ Wᶜ) {u v : V} (p : G.Walk u v) (hpD : InteriorIn p D)
    {w : V} (hw : w ∈ W) (hwu : w ≠ u) (hwv : w ≠ v) : w ∉ p.support := by
  intro hmem
  obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
  by_cases hi0 : i = 0
  · subst i
    exact hwu (by simpa using hi.symm)
  by_cases hin : i = p.length
  · subst i
    exact hwv (by simpa using hi.symm)
  · exact hDW (hpD i (by omega) (by omega)) (hi.symm ▸ hw)

private theorem consecutive_component_indices :
    ∀ t r : Fin 7, ThreeConsecutive t r → ThreeConsecutive t (r + 1) →
      ¬ThreeConsecutive t (r + 3) ∧ ¬ThreeConsecutive t (r + 5) ∧
      (¬ThreeConsecutive t (r + 2) ∨ ¬ThreeConsecutive t (r + 6)) := by
  decide +kernel

/-- Neighbors of one connected outside region in consecutive heptagram
bags are complete, provided its core neighborhood is confined to three
consecutive bags. The proof gives conflicting even and odd closures for
any supposed nonedge. -/
theorem FullHeptagram.component_consecutive_neighbors_complete
    {W D : Set V} {b : W → Fin 7}
    (h : FullHeptagram (G.induce W) b) (hG : OddHoleFree G)
    (hDW : D ⊆ Wᶜ) (hD : (G.induce D).Preconnected) (t : Fin 7)
    (hconf : ∀ w : W, (∃ x ∈ D, G.Adj w.val x) → ThreeConsecutive t (b w))
    (u v : W) (huD : ∃ x ∈ D, G.Adj u.val x) (hvD : ∃ x ∈ D, G.Adj v.val x)
    (hij : b v = b u + 1) : G.Adj u.val v.val := by
  classical
  by_contra hnAdj
  generalize hu : b u = r at hij
  have hv : b v = r + 1 := hij
  have ht0 : ThreeConsecutive t r := by simpa only [hu] using hconf u huD
  have ht1 : ThreeConsecutive t (r + 1) := by simpa only [hv] using hconf v hvD
  obtain ⟨h3, h5, h2or6⟩ := consecutive_component_indices t r ht0 ht1
  obtain ⟨q, hq, hqD⟩ := induced_path_through_connected D hD huD hvD
  have hmiss (w : W) (hw : ¬ThreeConsecutive t (b w)) :
      ∀ i, 0 < i → i < q.length → ¬G.Adj w.val (q.getVert i) := by
    intro i hi0 hil hadj
    exact hw (hconf w ⟨q.getVert i, hqD i hi0 hil, hadj⟩)
  have hnotmem (w : W) (hwu : b w ≠ b u) (hwv : b w ≠ b v) : w.val ∉ q.support :=
    not_mem_support_of_interior_in hDW q hqD w.property
      (fun heq => hwu (congrArg b (Subtype.ext heq)))
      (fun heq => hwv (congrArg b (Subtype.ext heq)))
  have heven : Even q.length := by
    rcases h2or6 with h2 | h6
    · obtain ⟨w, hw, huw⟩ := (h.linked_distance_two r).1 u hu
      have hvw : G.Adj v.val w.val := by
        by_contra hvw
        exact h.miss_triangle r u v w hu hv hw hnAdj hvw huw
      have hwu : b w ≠ b u := by rw [hw, hu]; fin_cases r <;> decide
      have hwv : b w ≠ b v := by rw [hw, hv]; fin_cases r <;> decide
      exact hG.even_of_external_common_neighbor q hq hnAdj w.val
        (hnotmem w hwu hwv) huw.symm hvw.symm (hmiss w (by rwa [hw]))
    · obtain ⟨w, hw, hwv⟩ := (h.linked_distance_two (r + 6)).2 v
        (by rw [hv]; fin_cases r <;> decide)
      have hwu : G.Adj w.val u.val := by
        by_contra hnwu
        exact h.miss_triangle (r + 6) w u v hw
          (by rw [hu]; fin_cases r <;> decide)
          (by rw [hv]; fin_cases r <;> decide) hnwu hnAdj hwv
      have hwune : b w ≠ b u := by rw [hw, hu]; fin_cases r <;> decide
      have hwvne : b w ≠ b v := by rw [hw, hv]; fin_cases r <;> decide
      exact hG.even_of_external_common_neighbor q hq hnAdj w.val
        (hnotmem w hwune hwvne) hwu hwv (hmiss w (by rwa [hw]))
  obtain ⟨e, he, hve⟩ := (h.linked_distance_two (r + 1)).1 v hv
  have he' : b e = r + 3 := by simpa [add_assoc] using he
  obtain ⟨d, hd, hed, hud⟩ := h.common_neighbor (r + 5) (r + 5)
    (Or.inr (Or.inl rfl)) e u
    (by rw [he']; fin_cases r <;> decide)
    (by rw [hu]; fin_cases r <;> decide)
  have hdune : b d ≠ b u := by rw [hd, hu]; fin_cases r <;> decide
  have hdvne : b d ≠ b v := by rw [hd, hv]; fin_cases r <;> decide
  have heune : b e ≠ b u := by rw [he', hu]; fin_cases r <;> decide
  have hevne : b e ≠ b v := by rw [he', hv]; fin_cases r <;> decide
  have hue : ¬G.Adj u.val e.val := h.opposite_nonadjacent u e (by rw [he', hu])
  have hdv : ¬G.Adj d.val v.val := h.opposite_nonadjacent d v
    (by rw [hd, hv]; fin_cases r <;> decide)
  have hodd := hG.odd_of_external_three_edge_closure q hq d.val e.val
    (hnotmem d hdune hdvne) (hnotmem e heune hevne) hud hed.symm hve.symm hue hdv
    (hmiss d (by rwa [hd])) (hmiss e (by rwa [he']))
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- A disjoint external four-edge closure forces an induced path to be even. -/
theorem OddHoleFree.even_of_external_four_edge_closure (hG : OddHoleFree G)
    {u v : V} (p : G.Walk u v) (hp : InducedWalk p) (a w b : V)
    (ha : a ∉ p.support) (hw : w ∉ p.support) (hb : b ∉ p.support)
    (hua : G.Adj u a) (haw : G.Adj a w) (hwb : G.Adj w b) (hbv : G.Adj b v)
    (hav : ¬G.Adj a v) (hab : ¬G.Adj a b) (hwu : ¬G.Adj w u)
    (hwv : ¬G.Adj w v) (hbu : ¬G.Adj b u)
    (hmissa : ∀ i, 0 < i → i < p.length → ¬G.Adj a (p.getVert i))
    (hmissw : ∀ i, 0 < i → i < p.length → ¬G.Adj w (p.getVert i))
    (hmissb : ∀ i, 0 < i → i < p.length → ¬G.Adj b (p.getVert i)) :
    Even p.length := by
  let q := p.cons hua.symm
  have hq : InducedWalk q := by
    apply hp.cons hua.symm ha
    intro i hi0 hil
    by_cases hi : i = p.length
    · simpa [hi] using hav
    · exact hmissa i hi0 (by omega)
  have hba : b ≠ a := by
    intro h
    exact hbu (h.symm ▸ hua.symm)
  have hwq : w ∉ q.support := by simpa [q, haw.ne.symm] using hw
  have hbq : b ∉ q.support := by simpa [q, hba] using hb
  have hmisswq : ∀ i, 0 < i → i < q.length → ¬G.Adj w (q.getVert i) := by
    intro i hi0 hil
    have hil' : i < p.length + 1 := hil
    change ¬G.Adj w ((p.cons hua.symm).getVert i)
    rw [SimpleGraph.Walk.getVert_cons _ _ (by omega)]
    by_cases hi1 : i = 1
    · simpa [hi1] using hwu
    · exact hmissw (i - 1) (by omega) (by omega)
  have hmissbq : ∀ i, 0 < i → i < q.length → ¬G.Adj b (q.getVert i) := by
    intro i hi0 hil
    have hil' : i < p.length + 1 := hil
    change ¬G.Adj b ((p.cons hua.symm).getVert i)
    rw [SimpleGraph.Walk.getVert_cons _ _ (by omega)]
    by_cases hi1 : i = 1
    · simpa [hi1] using hbu
    · exact hmissb (i - 1) (by omega) (by omega)
  have ho := hG.odd_of_external_three_edge_closure q hq w b hwq hbq haw hwb hbv
    hab hwv hmisswq hmissbq
  have ho' : Odd (p.length + 1) := by simpa [q] using ho
  obtain ⟨k, hk⟩ := ho'
  exact ⟨k, by omega⟩

private theorem same_bag_component_indices :
    ∀ t r : Fin 7, ThreeConsecutive t r →
      ¬ThreeConsecutive t (r + 3) ∧ ¬ThreeConsecutive t (r + 4) ∧
      (¬ThreeConsecutive t (r + 2) ∨ ¬ThreeConsecutive t (r + 5)) := by
  decide +kernel

/-- Either the opposite neighbor bag is complete to the given bag, or its
next neighbor is complete to it, supplying a four-edge closure. -/
theorem FullHeptagram.same_bag_connector_complete {b : V → Fin 7}
    (h : FullHeptagram G b) (r : Fin 7) :
    (BagsComplete G b r (r + 2) ∨ BagsComplete G b (r + 2) (r + 3)) ∧
    (BagsComplete G b r (r + 5) ∨ BagsComplete G b (r + 5) (r + 4)) := by
  obtain ⟨e, hd, hc⟩ := h.exceptional_index
  constructor
  · by_cases he : r + 1 = e
    · subst e
      right
      have hh := hc (r + 2) (Or.inr (Or.inr (Or.inl (by ring))))
      simpa [add_assoc] using hh
    · left
      have hh := hd (r + 1) he
      simpa [add_assoc] using hh
  · by_cases he : r + 6 = e
    · subst e
      right
      have hh := (hc (r + 4) (Or.inr (Or.inl (by ring)))).symm
      simpa [add_assoc] using hh
    · left
      have hh := (hd (r + 6) he).symm
      have h1 : r + 6 - 1 = r + 5 := by ring
      have h2 : r + 6 + 1 = r := by fin_cases r <;> decide
      simpa only [h1, h2] using hh

/-- Every induced same-bag path through a confined outside region is even.
This is the main parity claim in the no-V cutset construction. -/
theorem FullHeptagram.component_same_bag_paths_even
    {W D : Set V} {b : W → Fin 7}
    (h : FullHeptagram (G.induce W) b) (hG : OddHoleFree G)
    (hDW : D ⊆ Wᶜ) (t : Fin 7)
    (hconf : ∀ w : W, (∃ x ∈ D, G.Adj w.val x) → ThreeConsecutive t (b w))
    (u v : W) (huD : ∃ x ∈ D, G.Adj u.val x) (huv : b u = b v)
    (p : G.Walk u.val v.val) (hp : InducedWalk p) (hpD : InteriorIn p D) : Even p.length := by
  classical
  generalize hu : b u = r at huv
  have hv : b v = r := huv.symm
  have ht : ThreeConsecutive t r := by simpa only [hu] using hconf u huD
  obtain ⟨h3, h4, h2or5⟩ := same_bag_component_indices t r ht
  have hchoice : ∃ s l : Fin 7, ¬ThreeConsecutive t s ∧ ¬ThreeConsecutive t l ∧
      (l = r + 3 ∨ r = l + 3) ∧ (s = r + 2 ∨ r = s + 2) ∧
      (BagsComplete (G.induce W) b r s ∨ BagsComplete (G.induce W) b s l) := by
    rcases h2or5 with h2 | h5
    · exact ⟨r + 2, r + 3, h2, h3, Or.inl rfl, Or.inl rfl,
        (h.same_bag_connector_complete r).1⟩
    · exact ⟨r + 5, r + 4, h5, h4,
        Or.inr (by fin_cases r <;> decide), Or.inr (by fin_cases r <;> decide),
        (h.same_bag_connector_complete r).2⟩
  obtain ⟨s, l, hs, hl, hrl, hrs, hcomp⟩ := hchoice
  have hsr : s ≠ r := by
    intro heq
    subst s
    have hn : r ≠ r + 2 := by fin_cases r <;> decide
    exact hrs.elim hn hn
  have hlr : l ≠ r := by
    intro heq
    subst l
    have hn : r ≠ r + 3 := by fin_cases r <;> decide
    exact hrl.elim hn hn
  have hmiss (w : W) (hw : ¬ThreeConsecutive t (b w)) :
      ∀ i, 0 < i → i < p.length → ¬G.Adj w.val (p.getVert i) := by
    intro i hi0 hil hadj
    exact hw (hconf w ⟨p.getVert i, hpD i hi0 hil, hadj⟩)
  have hnotmem (w : W) (hw : b w ≠ r) : w.val ∉ p.support :=
    not_mem_support_of_interior_in hDW p hpD w.property
      (fun heq => hw ((congrArg b (Subtype.ext heq)).trans hu))
      (fun heq => hw ((congrArg b (Subtype.ext heq)).trans hv))
  have hnAdj : ¬G.Adj u.val v.val := h.same_bag_nonadjacent u v (hu.trans hv.symm)
  by_cases hcommon : ∃ w : W, b w = s ∧ G.Adj u.val w.val ∧ G.Adj v.val w.val
  · obtain ⟨w, hw, huw, hvw⟩ := hcommon
    exact hG.even_of_external_common_neighbor p hp hnAdj w.val
      (hnotmem w (by rwa [hw])) huw.symm hvw.symm (hmiss w (by rwa [hw]))
  have hsl : BagsComplete (G.induce W) b s l := by
    rcases hcomp with hcomp | hcomp
    · obtain ⟨w, hw⟩ := h.bag_surjective s
      exact False.elim (hcommon ⟨w, hw, hcomp u w hu hw, hcomp v w hv hw⟩)
    · exact hcomp
  have hnear : s = r + 1 ∨ s = r + 2 ∨ r = s + 1 ∨ r = s + 2 := by
    rcases hrs with hrs | hrs
    · exact Or.inr (Or.inl hrs)
    · exact Or.inr (Or.inr (Or.inr hrs))
  obtain ⟨a, ha, hua⟩ := (h.linked_of_near r s hnear).1 u hu
  obtain ⟨c, hc, hvc⟩ := (h.linked_of_near r s hnear).1 v hv
  obtain ⟨w, hw⟩ := h.bag_surjective l
  have hav : ¬G.Adj a.val v.val := fun hh => hcommon ⟨a, ha, hua, hh.symm⟩
  have hcu : ¬G.Adj c.val u.val := fun hh => hcommon ⟨c, hc, hh.symm, hvc⟩
  have hac : ¬G.Adj a.val c.val := h.same_bag_nonadjacent a c (ha.trans hc.symm)
  have hwu : ¬G.Adj w.val u.val := h.nonadjacent_of_opposite w u (by simpa only [hw, hu] using hrl.symm)
  have hwv : ¬G.Adj w.val v.val := h.nonadjacent_of_opposite w v (by simpa only [hw, hv] using hrl.symm)
  exact hG.even_of_external_four_edge_closure p hp a.val w.val c.val
    (hnotmem a (by rwa [ha])) (hnotmem w (by rwa [hw])) (hnotmem c (by rwa [hc]))
    hua (hsl a w ha hw) (hsl c w hc hw).symm hvc.symm hav hac hwu hwv hcu
    (hmiss a (by rwa [ha])) (hmiss w (by rwa [hw])) (hmiss c (by rwa [hc]))

private theorem distance_two_component_indices :
    ∀ t r : Fin 7, ThreeConsecutive t r → ThreeConsecutive t (r + 2) →
      ¬ThreeConsecutive t (r + 3) ∧ ¬ThreeConsecutive t (r + 5) := by
  decide +kernel

/-- Paths between the two extreme bags of a confined neighborhood have odd
length, using a three-edge closure in the opposite core bags. -/
theorem FullHeptagram.component_distance_two_paths_odd
    {W D : Set V} {b : W → Fin 7}
    (h : FullHeptagram (G.induce W) b) (hG : OddHoleFree G)
    (hDW : D ⊆ Wᶜ) (t : Fin 7)
    (hconf : ∀ w : W, (∃ x ∈ D, G.Adj w.val x) → ThreeConsecutive t (b w))
    (u v : W) (huD : ∃ x ∈ D, G.Adj u.val x) (hvD : ∃ x ∈ D, G.Adj v.val x)
    (huv : b v = b u + 2) (p : G.Walk u.val v.val)
    (hp : InducedWalk p) (hpD : InteriorIn p D) : Odd p.length := by
  generalize hu : b u = r at huv
  have hv : b v = r + 2 := huv
  have ht0 : ThreeConsecutive t r := by simpa only [hu] using hconf u huD
  have ht2 : ThreeConsecutive t (r + 2) := by simpa only [hv] using hconf v hvD
  obtain ⟨h3, h5⟩ := distance_two_component_indices t r ht0 ht2
  have hmiss (w : W) (hw : ¬ThreeConsecutive t (b w)) :
      ∀ i, 0 < i → i < p.length → ¬G.Adj w.val (p.getVert i) := by
    intro i hi0 hil hadj
    exact hw (hconf w ⟨p.getVert i, hpD i hi0 hil, hadj⟩)
  have hnotmem (w : W) (hwu : b w ≠ b u) (hwv : b w ≠ b v) : w.val ∉ p.support :=
    not_mem_support_of_interior_in hDW p hpD w.property
      (fun heq => hwu (congrArg b (Subtype.ext heq)))
      (fun heq => hwv (congrArg b (Subtype.ext heq)))
  obtain ⟨e, he, hve⟩ := (h.linked_consecutive (r + 2)).1 v hv
  have he' : b e = r + 3 := by simpa [add_assoc] using he
  obtain ⟨d, hd, hed, hud⟩ := h.common_neighbor (r + 5) (r + 5)
    (Or.inr (Or.inl rfl)) e u
    (by rw [he']; fin_cases r <;> decide)
    (by rw [hu]; fin_cases r <;> decide)
  have hdune : b d ≠ b u := by rw [hd, hu]; fin_cases r <;> decide
  have hdvne : b d ≠ b v := by rw [hd, hv]; fin_cases r <;> decide
  have heune : b e ≠ b u := by rw [he', hu]; fin_cases r <;> decide
  have hevne : b e ≠ b v := by rw [he', hv]; fin_cases r <;> decide
  have hue : ¬G.Adj u.val e.val := h.opposite_nonadjacent u e (by rw [he', hu])
  have hdv : ¬G.Adj d.val v.val := fun hh =>
    h.opposite_nonadjacent v d (by rw [hd, hv]; fin_cases r <;> decide) hh.symm
  exact hG.odd_of_external_three_edge_closure p hp d.val e.val
    (hnotmem d hdune hdvne) (hnotmem e heune hevne) hud hed.symm hve.symm hue hdv
    (hmiss d (by rwa [hd])) (hmiss e (by rwa [he']))

private theorem three_consecutive_distances :
    ∀ t i j : Fin 7, ThreeConsecutive t i → ThreeConsecutive t j → i ≠ j →
      j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by
  decide +kernel

/-- The entire core-neighborhood parity condition: a path through a
confined connected outside region is even precisely for same-bag ends. -/
theorem FullHeptagram.component_core_paths_parity
    {W D : Set V} {b : W → Fin 7}
    (h : FullHeptagram (G.induce W) b) (hG : OddHoleFree G)
    (hDW : D ⊆ Wᶜ) (hD : (G.induce D).Preconnected) (t : Fin 7)
    (hconf : ∀ w : W, (∃ x ∈ D, G.Adj w.val x) → ThreeConsecutive t (b w))
    (u v : W) (huD : ∃ x ∈ D, G.Adj u.val x) (hvD : ∃ x ∈ D, G.Adj v.val x)
    (p : G.Walk u.val v.val) (hp : InducedWalk p) (hpD : InteriorIn p D) :
    Even p.length ↔ b u = b v := by
  by_cases heq : b u = b v
  · exact ⟨fun _ => heq, fun _ =>
      h.component_same_bag_paths_even hG hDW t hconf u v huD heq p hp hpD⟩
  have hodd : Odd p.length := by
    rcases three_consecutive_distances t (b u) (b v) (hconf u huD) (hconf v hvD) heq with
      h1 | h1 | h2 | h2
    · have hadj := h.component_consecutive_neighbors_complete hG hDW hD t hconf u v huD hvD h1
      have hl := hp.length_eq_one_of_adj hadj
      simp [hl]
    · have hadj := h.component_consecutive_neighbors_complete hG hDW hD t hconf v u hvD huD h1
      have hl := hp.length_eq_one_of_adj hadj.symm
      simp [hl]
    · exact h.component_distance_two_paths_odd hG hDW t hconf u v huD hvD h2 p hp hpD
    · have hpD' : InteriorIn p.reverse D := by
        intro i hi0 hil
        have hil' : i < p.length := by simpa using hil
        rw [SimpleGraph.Walk.getVert_reverse]
        exact hpD (p.length - i) (by omega) (by omega)
      have hh := h.component_distance_two_paths_odd hG hDW t hconf v u hvD huD h2
        p.reverse hp.reverse hpD'
      simpa using hh
  exact ⟨fun heven => False.elim ((Nat.not_even_iff_odd.mpr hodd) heven),
    fun hsame => False.elim (heq hsame)⟩

end TwoP3
