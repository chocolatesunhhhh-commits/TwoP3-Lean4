import TwoP3Formal.PathParityAssembly
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Finite interval parity bookkeeping for the marked vertices of a path. -/
namespace TwoP3

noncomputable def adjacentMarks (A : ℕ → Prop) (l r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico l r).filter (fun i => A i ∧ A (i + 1))

@[simp] theorem mem_adjacentMarks (A : ℕ → Prop) (l r i : ℕ) :
    i ∈ adjacentMarks A l r ↔ l ≤ i ∧ i < r ∧ A i ∧ A (i + 1) := by
  classical
  simp [adjacentMarks, and_assoc]

theorem adjacentMarks_card_add (A : ℕ → Prop) {l k r : ℕ} (hlk : l ≤ k) (hkr : k ≤ r) :
    (adjacentMarks A l r).card = (adjacentMarks A l k).card + (adjacentMarks A k r).card := by
  classical
  have hu : adjacentMarks A l r = adjacentMarks A l k ∪ adjacentMarks A k r := by
    unfold adjacentMarks
    rw [← Finset.Ico_union_Ico_eq_Ico hlk hkr, Finset.filter_union]
  rw [hu, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [mem_adjacentMarks] at hi hj
  omega

/-- The parity of the distance between marked ends equals the parity of
the number of adjacent marked pairs, when every longer gap is even. -/
theorem marked_interval_parity (A : ℕ → Prop) {l r : ℕ} (hlr : l ≤ r)
    (hl : A l) (hr : A r)
    (hgap : ∀ i j, l ≤ i → i < j → j ≤ r → A i → A j →
      (∀ k, i < k → k < j → ¬A k) → j ≠ i + 1 → Even (j - i)) :
    Even (r - l) ↔ Even (adjacentMarks A l r).card := by
  classical
  have aux : ∀ n : ℕ, ∀ l r, r - l = n → l ≤ r → A l → A r →
      (∀ i j, l ≤ i → i < j → j ≤ r → A i → A j →
        (∀ k, i < k → k < j → ¬A k) → j ≠ i + 1 → Even (j - i)) →
      (Even (r - l) ↔ Even (adjacentMarks A l r).card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l r hlen hlr hl hr hg
      by_cases hm : ∃ k, l < k ∧ k < r ∧ A k
      · obtain ⟨k, hlk, hkr, hk⟩ := hm
        have hleft := ih (k - l) (by omega) l k rfl hlk.le hl hk
          (fun i j hli hij hjk => hg i j hli hij (hjk.trans hkr.le))
        have hright := ih (r - k) (by omega) k r rfl hkr.le hk hr
          (fun i j hki hij hjr => hg i j (hlk.le.trans hki) hij hjr)
        calc
          Even (r - l) ↔ Even ((k - l) + (r - k)) := by rw [show r - l = (k - l) + (r - k) by omega]
          _ ↔ (Even (k - l) ↔ Even (r - k)) := Nat.even_add
          _ ↔ (Even (adjacentMarks A l k).card ↔ Even (adjacentMarks A k r).card) := by
            rw [hleft, hright]
          _ ↔ Even (adjacentMarks A l r).card := by
            rw [adjacentMarks_card_add A hlk.le hkr.le, Nat.even_add]
      · have hno : ∀ k, l < k → k < r → ¬A k := fun k hlk hkr hk => hm ⟨k, hlk, hkr, hk⟩
        by_cases heq : l = r
        · subst r
          simp [adjacentMarks]
        by_cases hsucc : r = l + 1
        · subst r
          have hE : adjacentMarks A l (l + 1) = {l} := by
            ext i
            simp only [mem_adjacentMarks, Finset.mem_singleton]
            constructor
            · intro hh; omega
            · rintro rfl; exact ⟨le_rfl, by omega, hl, hr⟩
          simp [hE]
        have hempty : adjacentMarks A l r = ∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro i hi
          obtain ⟨hli, hir, hAi, hAi1⟩ := (mem_adjacentMarks A l r i).mp hi
          have hil : i = l := le_antisymm
            (le_of_not_gt (fun hlt => hno i hlt hir hAi)) hli
          have hir' : i + 1 = r := le_antisymm (by omega)
            (le_of_not_gt (fun hlt => hno (i + 1) (by omega) hlt hAi1))
          exact hsucc (by omega)
        have heven := hg l r le_rfl (by omega) le_rfl hl hr hno hsucc
        simp only [hempty, Finset.card_empty, even_zero, iff_true]
        exact heven
  exact aux (r - l) l r rfl hlr hl hr hgap

/-- Even adjacent-mark counts on successive blocks give an even total.
The block boundaries are a second marked set together with the two ends. -/
theorem adjacentMarks_even_of_blocks (A P : ℕ → Prop) {l r : ℕ} (hlr : l ≤ r)
    (hblock : ∀ i j, l ≤ i → i < j → j ≤ r → (i = l ∨ P i) → (j = r ∨ P j) →
      (∀ k, i < k → k < j → ¬P k) → Even (adjacentMarks A i j).card) :
    Even (adjacentMarks A l r).card := by
  classical
  have aux : ∀ n : ℕ, ∀ l r, r - l = n → l ≤ r →
      (∀ i j, l ≤ i → i < j → j ≤ r → (i = l ∨ P i) → (j = r ∨ P j) →
        (∀ k, i < k → k < j → ¬P k) → Even (adjacentMarks A i j).card) →
      Even (adjacentMarks A l r).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l r hlen hlr hb
      by_cases hm : ∃ k, l < k ∧ k < r ∧ P k
      · obtain ⟨k, hlk, hkr, hk⟩ := hm
        have hleft : Even (adjacentMarks A l k).card := by
          apply ih (k - l) (by omega) l k rfl hlk.le
          intro i j hli hij hjk hi hj hn
          apply hb i j hli hij (hjk.trans hkr.le) hi
          · exact Or.inr (hj.elim (fun heq => heq ▸ hk) id)
          · exact hn
        have hright : Even (adjacentMarks A k r).card := by
          apply ih (r - k) (by omega) k r rfl hkr.le
          intro i j hki hij hjr hi hj hn
          apply hb i j (hlk.le.trans hki) hij hjr
          · exact Or.inr (hi.elim (fun heq => heq ▸ hk) id)
          · exact hj
          · exact hn
        rw [adjacentMarks_card_add A hlk.le hkr.le]
        exact hleft.add hright
      · by_cases heq : l = r
        · subst r
          simp [adjacentMarks]
        · exact hb l r le_rfl (by omega) le_rfl (Or.inl rfl) (Or.inl rfl)
            (fun k hlk hkr hk => hm ⟨k, hlk, hkr, hk⟩)
  exact aux (r - l) l r rfl hlr hblock

/-- Trimming away unmarked ends leaves the adjacent-mark edges unchanged. -/
theorem adjacentMarks_trim (A : ℕ → Prop) {l a b r : ℕ}
    (hla : l ≤ a) (hab : a ≤ b) (hbr : b ≤ r)
    (hleft : ∀ i, l ≤ i → i < a → ¬A i)
    (hright : ∀ i, b < i → i ≤ r → ¬A i) :
    adjacentMarks A l r = adjacentMarks A a b := by
  ext i
  simp only [mem_adjacentMarks]
  constructor
  · rintro ⟨hli, hir, hAi, hAi1⟩
    have hai : a ≤ i := by by_contra hh; exact hleft i hli (by omega) hAi
    have hib : i < b := by by_contra hh; exact hright (i + 1) (by omega) (by omega) hAi1
    exact ⟨hai, hib, hAi, hAi1⟩
  · rintro ⟨hai, hib, hAi, hAi1⟩
    exact ⟨hla.trans hai, hib.trans_le hbr, hAi, hAi1⟩

theorem first_last_mark (A : ℕ → Prop) {l r : ℕ}
    (hex : ∃ i, l ≤ i ∧ i ≤ r ∧ A i) :
    ∃ a b, l ≤ a ∧ a ≤ b ∧ b ≤ r ∧ A a ∧ A b ∧
      (∀ i, l ≤ i → i < a → ¬A i) ∧ (∀ i, b < i → i ≤ r → ¬A i) := by
  classical
  let F := (Finset.Icc l r).filter A
  have hF : F.Nonempty := by
    obtain ⟨i, hli, hir, hi⟩ := hex
    exact ⟨i, by simp [F, hli, hir, hi]⟩
  let a := F.min' hF
  let b := F.max' hF
  have ha : a ∈ F := Finset.min'_mem _ _
  have hb : b ∈ F := Finset.max'_mem _ _
  have ha' : l ≤ a ∧ a ≤ r ∧ A a := by simpa [F, and_assoc] using ha
  have hb' : l ≤ b ∧ b ≤ r ∧ A b := by simpa [F, and_assoc] using hb
  refine ⟨a, b, ha'.1, Finset.min'_le _ _ hb, hb'.2.1, ha'.2.2, hb'.2.2, ?_, ?_⟩
  · intro i hli hia hi
    have hiF : i ∈ F := by simp [F, hli, show i ≤ r by omega, hi]
    have hh := Finset.min'_le F i hiF
    omega
  · intro i hbi hir hi
    have hiF : i ∈ F := by simp [F, show l ≤ i by omega, hir, hi]
    have hh := Finset.le_max' F i hiF
    omega

structure MarkedBlock (P : ℕ → Prop) (n l r : ℕ) : Prop where
  increasing : l < r
  bounded : r ≤ n
  left : l = 0 ∨ P l
  right : r = n ∨ P r
  no_internal : ∀ k, l < k → k < r → ¬P k

/-- The two marked-set bookkeeping argument used in n7.9. -/
theorem marked_path_even (A P : ℕ → Prop) (n : ℕ) (n0 : A 0) (nn : A n)
    (hgap : ∀ i j, i < j → j ≤ n → A i → A j →
      (∀ k, i < k → k < j → ¬A k) → j ≠ i + 1 → Even (j - i))
    (hblock : ∀ l r, MarkedBlock P n l r → (adjacentMarks A l r).Nonempty → Even (r - l))
    (hoffsets : ∀ l r, MarkedBlock P n l r → (adjacentMarks A l r).Nonempty →
      ∀ a b, l ≤ a → a ≤ b → b ≤ r → A a → A b →
        (∀ i, l ≤ i → i < a → ¬A i) → (∀ i, b < i → i ≤ r → ¬A i) →
        Even (a - l) ∧ Even (r - b)) : Even n := by
  classical
  have htotal : Even (adjacentMarks A 0 n).card := by
    apply adjacentMarks_even_of_blocks A P (Nat.zero_le _)
    intro l r _ hlr hrn hl hr hn
    let hb : MarkedBlock P n l r := ⟨hlr, hrn, hl, hr, hn⟩
    by_cases hempty : adjacentMarks A l r = ∅
    · simp [hempty]
    have hnon : (adjacentMarks A l r).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨i, hi⟩ := hnon
    have hnon : (adjacentMarks A l r).Nonempty := ⟨i, hi⟩
    obtain ⟨hli, hir, hAi, _⟩ := (mem_adjacentMarks A l r i).mp hi
    obtain ⟨a, b, hla, hab, hbr, hAa, hAb, hleft, hright⟩ :=
      first_last_mark A ⟨i, hli, hir.le, hAi⟩
    obtain ⟨hpref, hsuff⟩ := hoffsets l r hb hnon a b hla hab hbr hAa hAb hleft hright
    have hmid : Even (b - a) := by
      obtain ⟨x, hx⟩ := hblock l r hb hnon
      obtain ⟨y, hy⟩ := hpref
      obtain ⟨z, hz⟩ := hsuff
      exact ⟨x - y - z, by omega⟩
    rw [adjacentMarks_trim A hla hab hbr hleft hright]
    exact (marked_interval_parity A hab hAa hAb
      (fun i j _ hij hjb => hgap i j hij (hjb.trans (hbr.trans hrn)))).mp hmid
  have hh := (marked_interval_parity A (Nat.zero_le n) n0 nn
    (fun i j _ hij hjn => hgap i j hij hjn)).mpr htotal
  simpa using hh

end TwoP3
