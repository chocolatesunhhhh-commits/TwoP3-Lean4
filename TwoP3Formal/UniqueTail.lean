import TwoP3Formal.TailConfinement
import TwoP3Formal.PathOperations

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

theorem IsTail.vertex_not_complete {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} {p : G.Walk u v} (hp : H.IsTail t p) (k : ℕ) (hk : k ≤ p.length) :
    ¬H.IsCompleteVertex (p.getVert k) := by
  intro hc
  obtain ⟨w, hw⟩ := H.axioms.bag_surjective (t+1)
  exact hp.miss_near k hk w (Or.inr hw) (hc w)

theorem IsTail.tailRegion_nonV {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} {p : G.Walk u v} (hp : H.IsTail t p) :
    ∀ x ∈ tailRegion p, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧
      ∀ j, ¬H.IsVVertex j x := by
  rintro x ⟨k, hk0, hkl, rfl⟩
  exact ⟨hp.outside k hkl, hp.vertex_not_complete k hkl,
    fun j => hp.later_not_V k hk0 hkl j⟩

private theorem tail_type_indices : ∀ t j : Fin 7,
    t-3 ≠ j-1 → t-3 ≠ j+1 → t+3 ≠ j-1 → t+3 ≠ j+1 →
    t=j ∨ j=t+1 ∨ t=j+1 := by decide +kernel

/-- Distinct tail types of one vertex would have to be consecutive. -/
theorem IsTail.types_equal_or_consecutive {H : HeptagramBagSystem G}
    {t j : Fin 7} {u v w : V} {p : G.Walk u v} {q : G.Walk u w}
    (hp : H.IsTail t p) (hq : H.IsTail j q) : t=j ∨ j=t+1 ∨ t=j+1 := by
  obtain ⟨a, ha, hua⟩ := hp.first_minus
  obtain ⟨b, hb, hub⟩ := hp.first_plus
  apply tail_type_indices
  · intro he
    exact hq.miss_near 0 (Nat.zero_le _) a (Or.inl (ha.trans he)) (by simpa using hua)
  · intro he
    exact hq.miss_near 0 (Nat.zero_le _) a (Or.inr (ha.trans he)) (by simpa using hua)
  · intro he
    exact hq.miss_near 0 (Nat.zero_le _) b (Or.inl (hb.trans he)) (by simpa using hub)
  · intro he
    exact hq.miss_near 0 (Nat.zero_le _) b (Or.inr (hb.trans he)) (by simpa using hub)

theorem IsTail.positive_of_central_missed {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} {p : G.Walk u v} (hp : H.IsTail t p)
    (hm : ¬H.MeetsBag u t) : 0 < p.length := by
  by_contra hn
  have he : u=v := p.eq_of_length_eq_zero (by omega)
  exact hm (he ▸ hp.last_central)

private theorem four_tail_bags_not_consecutive : ∀ r t : Fin 7,
    ThreeConsecutive r t → ThreeConsecutive r (t+1) →
    ThreeConsecutive r (t-2) → ThreeConsecutive r (t+3) → False := by
  decide +kernel

/-- Consecutive tail types at one vertex contradict the connected-set
confinement conclusion and odd-hole exclusion. -/
theorem IsTail.not_consecutive_types {H : HeptagramBagSystem G} {t : Fin 7}
    {u v w : V} {p : G.Walk u v} {q : G.Walk u w}
    (hp : H.IsTail t p) (hq : H.IsTail (t+1) q)
    (hG : OddHoleFree G) (hconf : NoVConfinement H) : False := by
  have ht : (t+1)-1=t := by ring
  have hqm : (t+1)-3=t-2 := by ring
  have hpp : (t+1)+2=t+3 := by ring
  have hp0 : 0 < p.length := hp.positive_of_central_missed (by
    rintro ⟨a, ha, hua⟩
    exact hq.miss_near 0 (Nat.zero_le _) a (Or.inl (ha.trans ht.symm)) (by simpa using hua))
  have hq0 : 0 < q.length := hq.positive_of_central_missed (by
    rintro ⟨a, ha, hua⟩
    exact hp.miss_near 0 (Nat.zero_le _) a (Or.inr ha) (by simpa using hua))
  have hur : H.MeetsBag u (t-2) := hqm ▸ hq.first_minus
  obtain ⟨k, hk0, hkl, ak, hak, hpak⟩ :=
    hp.extra_neighbor_propagates hG hp0 (t-2) (Or.inl rfl) hur
  have hur' : H.MeetsBag u ((t+1)+2) := hpp.symm ▸ hp.first_plus
  obtain ⟨l, hl0, hll, bl, hbl, hqbl⟩ :=
    hq.extra_neighbor_propagates hG hq0 ((t+1)+2) (Or.inr rfl) hur'
  obtain ⟨a, ha, hva⟩ := hp.last_central
  obtain ⟨b, hb, hwb⟩ := hq.last_central
  have impossible (hc : (G.induce (tailRegion p ∪ tailRegion q)).Connected) : False := by
    obtain ⟨r, hr⟩ := hconf _ hc (by
      intro x hx
      rcases hx with hx | hx
      · exact hp.tailRegion_nonV x hx
      · exact hq.tailRegion_nonV x hx)
    apply four_tail_bags_not_consecutive r t
    · rw [← ha]
      exact hr a ⟨v, Or.inl ⟨p.length, hp0, le_rfl, by simp⟩, hva⟩
    · rw [← hb]
      exact hr b ⟨w, Or.inr ⟨q.length, hq0, le_rfl, by simp⟩, hwb⟩
    · rw [← hak]
      exact hr ak ⟨p.getVert k, Or.inl ⟨k, hk0, hkl, rfl⟩, hpak⟩
    · rw [← hpp, ← hbl]
      exact hr bl ⟨q.getVert l, Or.inr ⟨l, hl0, hll, rfl⟩, hqbl⟩
  have hpc := tailRegion_connected p hp0
  have hqc := tailRegion_connected q hq0
  have hsep : ∀ i j, 0 < i → i ≤ p.length → 0 < j → j ≤ q.length →
      p.getVert i ≠ q.getVert j ∧ ¬G.Adj (p.getVert i) (q.getVert j) := by
    intro i j hi0 hil hj0 hjl
    have hi : p.getVert i ∈ tailRegion p := ⟨i, hi0, hil, rfl⟩
    have hj : q.getVert j ∈ tailRegion q := ⟨j, hj0, hjl, rfl⟩
    constructor
    · intro he
      exact impossible (SimpleGraph.induce_union_connected hpc hqc
        ⟨p.getVert i, hi, by rwa [he]⟩)
    · intro hadj
      exact impossible (SimpleGraph.induce_connected_adj_union hpc hqc hi hj hadj)
  let R := p.reverse.append q
  have hR : InducedWalk R := hp.induced.reverse_append hq.induced hsep
  have hab : G.Adj a b := hp.central_complete a b ha hva (Or.inr (Or.inr (Or.inl hb)))
  have han : a.val ∉ R.support := by
    simp only [R, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse]
    exact not_or.mpr ⟨hp.core_not_mem_support a, hq.core_not_mem_support a⟩
  have hbn : b.val ∉ R.support := by
    simp only [R, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse]
    exact not_or.mpr ⟨hp.core_not_mem_support b, hq.core_not_mem_support b⟩
  have hvb : ¬G.Adj v b := by
    simpa using hp.miss_near p.length le_rfl b (Or.inr hb)
  have haw : ¬G.Adj a w := by
    have hh := hq.miss_near q.length le_rfl a (Or.inl (ha.trans ht.symm))
    simpa only [SimpleGraph.Walk.getVert_length, G.adj_comm] using hh
  have hma : ∀ i, 0 < i → i < R.length → ¬G.Adj a (R.getVert i) := by
    intro i hi0 hil
    simp only [R, SimpleGraph.Walk.getVert_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.getVert_reverse]
    split_ifs with hi
    · exact fun h => hp.earlier_miss_central (p.length-i) (by omega) a ha h.symm
    · exact fun h => hq.miss_near (i-p.length) (by simpa [R] using (show i-p.length ≤ q.length by
        simp only [R, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hil; omega))
        a (Or.inl (ha.trans ht.symm)) h.symm
  have hmb : ∀ i, 0 < i → i < R.length → ¬G.Adj b (R.getVert i) := by
    intro i hi0 hil
    simp only [R, SimpleGraph.Walk.getVert_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.getVert_reverse]
    split_ifs with hi
    · exact fun h => hp.miss_near (p.length-i) (by omega) b (Or.inr hb) h.symm
    · exact fun h => hq.earlier_miss_central (i-p.length) (by
        simp only [R, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hil; omega)
        b hb h.symm
  have ho := hG.odd_of_external_three_edge_closure R hR a b han hbn
    hva hab hwb.symm hvb haw hma hmb
  have he : Even R.length := by
    simpa only [R, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      using hp.even_length.add hq.even_length
  exact (Nat.not_even_iff_odd.mpr ho) he

/-- The manuscript's unique-tail-type lemma, with the earlier no-tail
connected-set result stated explicitly as its only preparatory input. -/
theorem unique_tail_type (H : HeptagramBagSystem G) (hG : OddHoleFree G)
    (hconf : NoVConfinement H) {t j : Fin 7} {u v w : V}
    {p : G.Walk u v} {q : G.Walk u w} (hp : H.IsTail t p) (hq : H.IsTail j q) : t=j := by
  rcases hp.types_equal_or_consecutive hq with he | he | he
  · exact he
  · subst j
    exact False.elim (hp.not_consecutive_types hq hG hconf)
  · subst t
    exact False.elim (hq.not_consecutive_types hp hG hconf)

end HeptagramBagSystem
end TwoP3
