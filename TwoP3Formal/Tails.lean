import TwoP3Formal.HeptagramNormalization
import TwoP3Formal.PathParity

/-! Exact tail definitions and their elementary consequences. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

structure HeptagramBagSystem (G : SimpleGraph V) where
  carrier : Set V
  bag : carrier → Fin 7
  axioms : FullHeptagram (G.induce carrier) bag

namespace HeptagramBagSystem

def MeetsBag (H : HeptagramBagSystem G) (v : V) (i : Fin 7) : Prop :=
  ∃ w : H.carrier, H.bag w = i ∧ G.Adj v w

def IsCompleteVertex (H : HeptagramBagSystem G) (v : V) : Prop :=
  ∀ w : H.carrier, G.Adj v w

/-- The six manuscript tail conditions. Walk length counts edges. -/
structure IsTail (H : HeptagramBagSystem G) (t : Fin 7)
    {u v : V} (p : G.Walk u v) : Prop where
  induced : InducedWalk p
  even_length : Even p.length
  outside : ∀ k, k ≤ p.length → p.getVert k ∉ H.carrier
  first_minus : H.MeetsBag u (t - 3)
  first_plus : H.MeetsBag u (t + 3)
  later_miss_opposite : ∀ k, 0 < k → k ≤ p.length → ∀ w : H.carrier,
    (H.bag w = t - 3 ∨ H.bag w = t + 3) → ¬G.Adj (p.getVert k) w
  miss_near : ∀ k, k ≤ p.length → ∀ w : H.carrier,
    (H.bag w = t - 1 ∨ H.bag w = t + 1) → ¬G.Adj (p.getVert k) w
  miss_one_two : ∃ r : Fin 7, (r = t - 2 ∨ r = t + 2) ∧
    ∀ k, k ≤ p.length → ∀ w : H.carrier, H.bag w = r → ¬G.Adj (p.getVert k) w
  last_central : H.MeetsBag v t
  earlier_miss_central : ∀ k, k < p.length → ∀ w : H.carrier,
    H.bag w = t → ¬G.Adj (p.getVert k) w
  opposite_complete : ∀ a b : H.carrier, H.bag a = t - 3 → G.Adj u a →
    H.bag b = t + 3 → G.Adj u b → G.Adj a b
  minus_misses_plus : ∀ a b : H.carrier, H.bag a = t - 3 → G.Adj u a →
    H.bag b = t + 3 → ¬G.Adj u b → ¬G.Adj a b
  plus_misses_minus : ∀ a b : H.carrier, H.bag a = t + 3 → G.Adj u a →
    H.bag b = t - 3 → ¬G.Adj u b → ¬G.Adj a b
  central_complete : ∀ a b : H.carrier, H.bag a = t → G.Adj v a →
    (H.bag b = t - 2 ∨ H.bag b = t - 1 ∨
      H.bag b = t + 1 ∨ H.bag b = t + 2) → G.Adj a b

def IsVVertex (H : HeptagramBagSystem G) (t : Fin 7) (u : V) : Prop :=
  ∃ (v : V) (p : G.Walk u v), H.IsTail t p

theorem IsTail.first_outside {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} {p : G.Walk u v} (hp : H.IsTail t p) : u ∉ H.carrier := by
  simpa using hp.outside 0 (Nat.zero_le _)

theorem IsTail.first_not_complete {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} {p : G.Walk u v} (hp : H.IsTail t p) : ¬H.IsCompleteVertex u := by
  intro hc
  obtain ⟨w, hw⟩ := H.axioms.bag_surjective (t + 1)
  have hn := hp.miss_near 0 (Nat.zero_le _) w (Or.inr hw)
  exact hn (by simpa using hc w)

theorem IsTail.core_not_mem_support {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} {p : G.Walk u v} (hp : H.IsTail t p) (w : H.carrier) :
    w.val ∉ p.support := by
  intro hw
  obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
  exact hp.outside k hkl (hk ▸ w.property)

/-- Remark 5.1 for a positive-length tail: an additional neighbor bag of
the first vertex must also be seen after the first vertex. -/
theorem IsTail.extra_neighbor_propagates {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} {p : G.Walk u v} (hp : H.IsTail t p) (hG : OddHoleFree G)
    (hpos : 0 < p.length) (r : Fin 7) (hr : r = t - 2 ∨ r = t + 2)
    (hur : H.MeetsBag u r) :
    ∃ k, 0 < k ∧ k ≤ p.length ∧ H.MeetsBag (p.getVert k) r := by
  by_contra hn
  have hmiss : ∀ k, 0 < k → k ≤ p.length → ∀ w : H.carrier,
      H.bag w = r → ¬G.Adj (p.getVert k) w := by
    intro k hk0 hkl w hw hadj
    exact hn ⟨k, hk0, hkl, w, hw, hadj⟩
  obtain ⟨w, hw, huw⟩ := hur
  obtain ⟨a, ha, hva⟩ := hp.last_central
  have haw : G.Adj a w := hp.central_complete a w ha hva (by
    rcases hr with hr | hr
    · exact Or.inl (hw.trans hr)
    · exact Or.inr (Or.inr (Or.inr (hw.trans hr))))
  have hua : ¬G.Adj u a := by
    simpa using hp.earlier_miss_central 0 hpos a ha
  have hwv : ¬G.Adj w v := by
    have hh := hmiss p.length hpos le_rfl w hw
    simpa only [SimpleGraph.Walk.getVert_length, G.adj_comm] using hh
  have hdmiss : ∀ k, 0 < k → k < p.length → ¬G.Adj w (p.getVert k) := by
    intro k hk0 hkl h
    exact hmiss k hk0 hkl.le w hw h.symm
  have hamiss : ∀ k, 0 < k → k < p.length → ¬G.Adj a (p.getVert k) := by
    intro k _ hkl h
    exact hp.earlier_miss_central k hkl a ha h.symm
  have hodd := hG.odd_of_external_three_edge_closure p hp.induced w a
    (hp.core_not_mem_support w) (hp.core_not_mem_support a)
    huw haw.symm hva.symm hua hwv hdmiss hamiss
  exact (Nat.not_even_iff_odd.mpr hodd) hp.even_length

private theorem remaining_bag_indices (t i : Fin 7)
    (hm3 : i ≠ t - 3) (hp3 : i ≠ t + 3)
    (hm1 : i ≠ t - 1) (hp1 : i ≠ t + 1) :
    i = t ∨ i = t - 2 ∨ i = t + 2 := by
  revert t i
  decide

theorem IsTail.later_neighbors {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} {p : G.Walk u v} (hp : H.IsTail t p)
    (k : ℕ) (hk0 : 0 < k) (hkl : k ≤ p.length)
    (w : H.carrier) (hw : G.Adj (p.getVert k) w) :
    H.bag w = t ∨ H.bag w = t - 2 ∨ H.bag w = t + 2 := by
  apply remaining_bag_indices
  · exact fun h => hp.later_miss_opposite k hk0 hkl w (Or.inl h) hw
  · exact fun h => hp.later_miss_opposite k hk0 hkl w (Or.inr h) hw
  · exact fun h => hp.miss_near k hkl w (Or.inl h) hw
  · exact fun h => hp.miss_near k hkl w (Or.inr h) hw

private theorem no_opposite_pair_remaining (t r j : Fin 7)
    (hr : r = t - 2 ∨ r = t + 2)
    (hm : j - 3 = t ∨ j - 3 = t - 2 ∨ j - 3 = t + 2)
    (hp : j + 3 = t ∨ j + 3 = t - 2 ∨ j + 3 = t + 2)
    (hmr : j - 3 ≠ r) (hpr : j + 3 ≠ r) : False := by
  revert t r j
  decide

/-- No noninitial tail vertex is a V-vertex of any type. This follows from
the permitted neighbor bags in the tail definition, with no use of the
path-obstruction lemma. -/
theorem IsTail.later_not_V {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} {p : G.Walk u v} (hp : H.IsTail t p)
    (k : ℕ) (hk0 : 0 < k) (hkl : k ≤ p.length) (j : Fin 7) :
    ¬H.IsVVertex j (p.getVert k) := by
  rintro ⟨z, q, hq⟩
  obtain ⟨r, hr, hmiss⟩ := hp.miss_one_two
  obtain ⟨a, ha, hxa⟩ := hq.first_minus
  obtain ⟨b, hb, hxb⟩ := hq.first_plus
  have ham := hp.later_neighbors k hk0 hkl a hxa
  have hbp := hp.later_neighbors k hk0 hkl b hxb
  rw [ha] at ham
  rw [hb] at hbp
  have har : j - 3 ≠ r := fun h => hmiss k hkl a (ha.trans h) hxa
  have hbr : j + 3 ≠ r := fun h => hmiss k hkl b (hb.trans h) hxb
  exact no_opposite_pair_remaining t r j hr ham hbp har hbr

end HeptagramBagSystem
end TwoP3
