import TwoP3Formal.Tails

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {b : V → Fin 7}

/-- If two consecutive linked bags split into two anticomplete classes,
the next bag is complete to both. This uses only (S3)--(S5). -/
theorem FullHeptagram.complete_next_of_split
    (h : FullHeptagram G b) (i : Fin 7) (N : V → Prop)
    (hn : ∃ a, b a=i ∧ N a) (hm : ∃ a, b a=i ∧ ¬N a)
    (hpres : ∀ a c, b a=i → b c=i+1 → G.Adj a c → (N a ↔ N c)) :
    ∀ w, b w=i+2 → ∀ a, (b a=i ∨ b a=i+1) → G.Adj w a := by
  classical
  obtain ⟨n, hn, hNn⟩ := hn
  obtain ⟨m, hm, hNm⟩ := hm
  obtain ⟨n', hn', hnn'⟩ := (h.linked_consecutive i).1 n hn
  have hNn' := (hpres n n' hn hn' hnn').mp hNn
  obtain ⟨m', hm', hmm'⟩ := (h.linked_consecutive i).1 m hm
  have hNm' : ¬N m' := fun hh => hNm ((hpres m m' hm hm' hmm').mpr hh)
  have hcross (a c : V) (ha : b a=i) (hc : b c=i+1)
      (hx : N a) (hy : ¬N c) : ¬G.Adj a c :=
    fun hadj => hy ((hpres a c ha hc hadj).mp hx)
  have hcross' (a c : V) (ha : b a=i) (hc : b c=i+1)
      (hx : ¬N a) (hy : N c) : ¬G.Adj a c :=
    fun hadj => hx ((hpres a c ha hc hadj).mpr hy)
  intro w hw
  have hwM : ∃ a, b a=i ∧ ¬N a ∧ G.Adj a w := by
    by_contra hnM
    have hmissM : ∀ a, b a=i → ¬N a → ¬G.Adj a w := by
      intro a ha haN hadj
      exact hnM ⟨a, ha, haN, hadj⟩
    obtain ⟨a, ha, haw⟩ := (h.linked_distance_two i).2 w hw
    have hNa : N a := by by_contra hNa; exact hmissM a ha hNa haw
    have hm'w : G.Adj m' w := by
      by_contra hm'w
      exact h.miss_triangle i a m' w ha hm' hw (hcross a m' ha hm' hNa hNm') hm'w haw
    exact hmissM m hm hNm (h.close_triangle i m m' w hm hm' hw hmm' hm'w)
  obtain ⟨a, ha, hNa, haw⟩ := hwM
  have hwN2 : ∀ c, b c=i+1 → N c → G.Adj c w := by
    intro c hc hNc
    by_contra hnAdj
    exact h.miss_triangle i a c w ha hc hw (hcross' a c ha hc hNa hNc) hnAdj haw
  have hwN1 : ∀ c, b c=i → N c → G.Adj c w := by
    intro c hc hNc
    obtain ⟨d, hd, hcd⟩ := (h.linked_consecutive i).1 c hc
    exact h.close_triangle i c d w hc hd hw hcd
      (hwN2 d hd ((hpres c d hc hd hcd).mp hNc))
  have hwM2 : ∀ c, b c=i+1 → ¬N c → G.Adj c w := by
    intro c hc hNc
    by_contra hnAdj
    exact h.miss_triangle i n c w hn hc hw (hcross n c hn hc hNn hNc) hnAdj
      (hwN1 n hn hNn)
  have hwM1 : ∀ c, b c=i → ¬N c → G.Adj c w := by
    intro c hc hNc
    obtain ⟨d, hd, hcd⟩ := (h.linked_consecutive i).1 c hc
    exact h.close_triangle i c d w hc hd hw hcd
      (hwM2 d hd (fun hh => hNc ((hpres c d hc hd hcd).mpr hh)))
  intro c hc
  rcases hc with hc | hc <;> by_cases hNc : N c
  · exact (hwN1 c hc hNc).symm
  · exact (hwM1 c hc hNc).symm
  · exact (hwN2 c hc hNc).symm
  · exact (hwM2 c hc hNc).symm

namespace HeptagramBagSystem

theorem IsTail.complete_opposites_of_bags_complete {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} {p : G.Walk u v} (hp : H.IsTail t p)
    (hc : BagsComplete (G.induce H.carrier) H.bag (t-3) (t+3)) :
    ∀ a : H.carrier, (H.bag a=t-3 ∨ H.bag a=t+3) → G.Adj u a := by
  intro a ha
  rcases ha with ha | ha
  · obtain ⟨b, hb, hub⟩ := hp.first_plus
    by_contra hua
    exact hp.plus_misses_minus b a hb hub ha hua (hc a b ha hb).symm
  · obtain ⟨b, hb, hub⟩ := hp.first_minus
    by_contra hua
    exact hp.minus_misses_plus b a hb hub ha hua (hc b a hb ha)

/-- Manuscript Lemma 5.10 / imported CRST 7.4, derived from the axioms
and tail condition (5), with no K4-freeness assumption. -/
theorem IsTail.complete_near_opposites {H : HeptagramBagSystem G} {t : Fin 7}
    {u v : V} {p : G.Walk u v} (hp : H.IsTail t p)
    (hn : ¬∀ a : H.carrier, (H.bag a=t-3 ∨ H.bag a=t+3) → G.Adj u a) :
    ∀ w a : H.carrier, (H.bag w=t-2 ∨ H.bag w=t+2) →
      (H.bag a=t-3 ∨ H.bag a=t+3) → G.Adj w a := by
  classical
  let i := t+3
  let N : H.carrier → Prop := fun a => G.Adj u a
  have ht : i+1=t-3 := by dsimp [i]; fin_cases t <;> decide
  have hpres : ∀ a c : H.carrier, H.bag a=i → H.bag c=i+1 →
      G.Adj a c → (N a ↔ N c) := by
    intro a c ha hc hac
    have hc' : H.bag c=t-3 := hc.trans ht
    constructor
    · intro hNa
      by_contra hNc
      exact hp.plus_misses_minus a c ha hNa hc' hNc hac
    · intro hNc
      by_contra hNa
      exact hp.minus_misses_plus c a hc' hNc ha hNa hac.symm
  obtain ⟨a, ha, hNa⟩ := hp.first_plus
  obtain ⟨c, hc, hNc⟩ := hp.first_minus
  have hmiss : ∃ m : H.carrier, H.bag m=i ∧ ¬N m := by
    push_neg at hn
    obtain ⟨z, hz, hnz⟩ := hn
    rcases hz with hz | hz
    · obtain ⟨m, hm, hmz⟩ := (H.axioms.linked_consecutive i).2 z (hz.trans ht.symm)
      exact ⟨m, hm, fun hNm => hnz ((hpres m z hm (hz.trans ht.symm) hmz).mp hNm)⟩
    · exact ⟨z, hz, hnz⟩
  obtain ⟨m, hm, hNm⟩ := hmiss
  obtain ⟨n, hn, hmn⟩ := (H.axioms.linked_consecutive i).1 m hm
  have hNn : ¬N n := fun hh => hNm ((hpres m n hm hn hmn).mpr hh)
  have hr := H.axioms.complete_next_of_split i N ⟨a, ha, hNa⟩ ⟨m, hm, hNm⟩ hpres
  let r := -(i+1)
  have hrc : -H.bag c=r := by dsimp [r]; rw [hc, ht]
  have hrn : -H.bag n=r := by dsimp [r]; rw [hn]
  have hleft := H.axioms.reflect.complete_next_of_split r N
    ⟨c, hrc, hNc⟩ ⟨n, hrn, hNn⟩ (by
      intro x y hx hy hxy
      have hx' : H.bag x=i+1 := by
        have he := neg_eq_iff_eq_neg.mp hx
        simpa [r] using he
      have hy' : H.bag y=i := by
        have he := neg_eq_iff_eq_neg.mp hy
        dsimp [r] at he
        calc H.bag y = -(-(i+1)+1) := he
             _ = i := by ring
      exact (hpres y x hy' hx' hxy.symm).symm)
  intro w z hw hz
  rcases hw with hw | hw
  · apply hr w
    · rw [hw]; dsimp [i]; fin_cases t <;> decide
    · rcases hz with hz | hz
      · exact Or.inr (hz.trans ht.symm)
      · exact Or.inl hz
  · apply hleft w
    · rw [hw]; dsimp [r,i]; ring
    · rcases hz with hz | hz
      · left; rw [hz]; dsimp [r,i]; fin_cases t <;> decide
      · right; rw [hz]; dsimp [r,i]; ring

theorem IsTail.consecutive_common_neighbor {H : HeptagramBagSystem G} {t : Fin 7}
    {u s v w : V} {p : G.Walk u s} {q : G.Walk v w}
    (hp : H.IsTail t p) (hq : H.IsTail (t+1) q) :
    ∃ a : H.carrier, H.bag a=t-3 ∧ G.Adj u a ∧ G.Adj v a := by
  classical
  by_cases hc : ∀ a : H.carrier, H.bag a=t-3 → G.Adj u a
  · obtain ⟨a, ha, hva⟩ := hq.first_plus
    have ha' : H.bag a=t-3 := by rw [ha]; fin_cases t <;> decide
    exact ⟨a, ha', hc a ha', hva⟩
  · have hn : ¬∀ a : H.carrier, (H.bag a=t-3 ∨ H.bag a=t+3) → G.Adj u a :=
      fun hh => hc (fun a ha => hh a (Or.inl ha))
    have hcomplete := hq.complete_opposites_of_bags_complete (by
      intro a b ha hb
      apply hp.complete_near_opposites hn a b
      · left; rw [ha]; ring
      · left; rw [hb]; fin_cases t <;> decide)
    obtain ⟨a, ha, hua⟩ := hp.first_minus
    exact ⟨a, ha, hua, hcomplete a (Or.inr (by rw [ha]; fin_cases t <;> decide))⟩

end HeptagramBagSystem
end TwoP3
