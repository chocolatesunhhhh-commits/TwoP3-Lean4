import TwoP3Formal.NoTailCompletion
import TwoP3Formal.NoTailPatternCertificates

/-! Endpoint label sets for arbitrary induced paths in the no-tail proof. -/
namespace TwoP3
open SimpleGraph FullHeptagram
namespace HeptagramBagSystem
variable {V : Type*} {G : SimpleGraph V} {H : HeptagramBagSystem G}

/-- The core bag labels met by a vertex set. -/
noncomputable def neighborIndices (H : HeptagramBagSystem G) (X : Set V) : Finset (Fin 7) := by
  classical
  exact Finset.univ.filter (fun i => ∃ w : H.carrier,
    H.bag w = i ∧ ∃ x ∈ X, G.Adj x w)

@[simp] theorem mem_neighborIndices (H : HeptagramBagSystem G) (X : Set V) (i : Fin 7) :
    i ∈ H.neighborIndices X ↔ ∃ w : H.carrier,
      H.bag w = i ∧ ∃ x ∈ X, G.Adj x w := by
  classical
  simp [neighborIndices]

theorem neighborIndices_mono (H : HeptagramBagSystem G) {X Y : Set V} (h : X ⊆ Y) :
    H.neighborIndices X ⊆ H.neighborIndices Y := by
  intro i hi
  obtain ⟨w, hw, x, hx, hxw⟩ := (H.mem_neighborIndices X i).mp hi
  exact (H.mem_neighborIndices Y i).mpr ⟨w, hw, x, h hx, hxw⟩

/-- The prefix and suffix neighborhood labels of a nonempty path. -/
structure PathLabelEnds (H : HeptagramBagSystem G) {u v : V} (q : G.Walk u v)
    (A B : Finset (Fin 7)) : Prop where
  cover : H.neighborIndices {z | z ∈ q.support} = A ∪ B
  left_meets : ∀ i ∈ A, i ∉ B → H.MeetsBag u i
  right_meets : ∀ i ∈ B, i ∉ A → H.MeetsBag v i
  left_only : ∀ w : H.carrier, H.bag w ∉ B →
    ∀ z ∈ q.support, z ≠ u → ¬G.Adj z w
  right_only : ∀ w : H.carrier, H.bag w ∉ A →
    ∀ z ∈ q.support, z ≠ v → ¬G.Adj z w

namespace PathLabelEnds
variable {u v : V} {q : G.Walk u v} {A B : Finset (Fin 7)}

theorem reverse (h : H.PathLabelEnds q A B) : H.PathLabelEnds q.reverse B A := by
  refine ⟨?_, h.right_meets, h.left_meets, ?_, ?_⟩
  · simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse, Finset.union_comm] using h.cover
  · intro w hw z hz hzv
    exact h.right_only w hw z (by simpa using hz) hzv
  · intro w hw z hz hzu
    exact h.left_only w hw z (by simpa using hz) hzu

theorem miss_all (h : H.PathLabelEnds q A B) (w : H.carrier)
    (hw : H.bag w ∉ A ∪ B) : ∀ z ∈ q.support, ¬G.Adj w z := by
  intro z hz hwz
  apply hw
  rw [← h.cover]
  exact (H.mem_neighborIndices _ _).mpr ⟨w, rfl, z, hz, hwz.symm⟩

theorem endAttachments (h : H.PathLabelEnds q A B)
    (hout : ∀ z ∈ q.support, z ∉ H.carrier)
    (a b : H.carrier) (ha : H.bag a ∉ B) (hua : G.Adj u a)
    (hb : H.bag b ∉ A) (hvb : G.Adj v b) : EndAttachments q a.val b.val := by
  refine ⟨fun hz => hout a hz a.property, fun hz => hout b hz b.property,
    hua.symm, hvb.symm, ?_, ?_⟩
  · intro z hz hzu haz
    exact h.left_only a ha z hz hzu haz.symm
  · intro z hz hzv hbz
    exact h.right_only b hb z hz hzv hbz.symm

private theorem shape_misses : ∀ t r : Fin 7, (r = t - 2 ∨ r = t + 2) →
    (∀ i : Fin 7, (i = t - 1 ∨ i = t + 1) →
      ¬(i = t - 3 ∨ i = t + 3 ∨ i = t ∨ i = r)) ∧
    ∃ s : Fin 7, (s = t - 2 ∨ s = t + 2) ∧
      ¬(s = t - 3 ∨ s = t + 3 ∨ s = t ∨ s = r) := by
  decide +kernel

/-- The surviving finite label shape gives all tail location clauses. -/
theorem skeleton_of_shape (h : H.PathLabelEnds q A B) (hq : InducedWalk q)
    (hout : ∀ z ∈ q.support, z ∉ H.carrier) (heven : Even q.length)
    {t r : Fin 7} (hs : TailLabelShape A B t r) : H.TailSkeleton t q := by
  rcases hs with ⟨hr, hmA, hmB, hpA, hpB, htB, htA, hshape⟩
  obtain ⟨hnear, s, hs, hsmiss⟩ := shape_misses t r hr
  refine {
    induced := hq
    even_length := heven
    outside := fun k _ => hout _ (q.getVert_mem_support k)
    first_minus := h.left_meets _ hmA hmB
    first_plus := h.left_meets _ hpA hpB
    later_miss_opposite := ?_
    miss_near := ?_
    miss_one_two := ?_
    last_central := h.right_meets _ htB htA
    earlier_miss_central := ?_ }
  · intro k hk0 hkl w hw
    have hwB : H.bag w ∉ B := by
      rcases hw with hw | hw
      · simpa only [hw] using hmB
      · simpa only [hw] using hpB
    apply h.left_only w hwB _ (q.getVert_mem_support k)
    intro hku
    have heq := hq.1.getVert_injOn hkl (show 0 ≤ q.length by omega)
      (by simpa only [SimpleGraph.Walk.getVert_zero] using hku)
    omega
  · intro k _ w hw hkw
    have hi : H.bag w ∈ A ∪ B := by
      rw [← h.cover]
      exact (H.mem_neighborIndices _ _).mpr ⟨w, rfl, _, q.getVert_mem_support k, hkw⟩
    exact hnear _ hw (hshape _ hi)
  · refine ⟨s, hs, ?_⟩
    intro k _ w hw hkw
    apply hsmiss
    apply hshape s
    rw [← h.cover]
    exact (H.mem_neighborIndices _ _).mpr ⟨w, hw, _, q.getVert_mem_support k, hkw⟩
  · intro k hkl w hw
    apply h.right_only w (by simpa only [hw] using htA) _ (q.getVert_mem_support k)
    intro hkv
    have heq := hq.1.getVert_injOn hkl.le (show q.length ≤ q.length from le_rfl)
      (by simpa only [SimpleGraph.Walk.getVert_length] using hkv)
    omega

private theorem core_ne_of_bag_ne {a b : H.carrier} (hab : H.bag a ≠ H.bag b) :
    a.val ≠ b.val := fun h => hab (congrArg H.bag (Subtype.ext h))

theorem even_length_of_nonconsecutive (h : H.PathLabelEnds q A B)
    (hG : OddHoleFree G) (hq : InducedWalk q)
    (hout : ∀ z ∈ q.support, z ∉ H.carrier)
    (hA : HeptaConsecutiveSet A) (hB : HeptaConsecutiveSet B)
    (hU : ¬HeptaConsecutiveSet (A ∪ B)) : Even q.length := by
  obtain ⟨w, haA, haB, hbB, hbA, hab, hc, hac, hbc⟩ :=
    hepta_common_witness A B hA hB hU
  obtain ⟨a, ha, hua⟩ := h.left_meets w.a haA haB
  obtain ⟨b, hb, hvb⟩ := h.right_meets w.b hbB hbA
  have habO : HeptaOpposite (H.bag a) (H.bag b) := by simpa only [ha, hb] using hab
  obtain ⟨c, hcbag, hacG, hbcG⟩ := H.axioms.common_neighbor_of_opposite a b w.c habO
    (by simpa only [ha] using hac) (by simpa only [hb] using hbc)
  have tips := h.endAttachments hout a b (by simpa only [ha] using haB) hua
    (by simpa only [hb] using hbA) hvb
  exact tips.even_of_common_neighbor hq hG (core_ne_of_bag_ne habO.ne)
    (H.axioms.nonadjacent_of_opposite a b habO) c
    (fun hz => hout c hz c.property) hacG.symm hbcG.symm
    (h.miss_all c (by simpa only [hcbag] using hc))

/-- Any exterior induced three-edge closure contradicts the even path. -/
theorem no_three_edge_closure (h : H.PathLabelEnds q A B)
    (hG : OddHoleFree G) (hq : InducedWalk q)
    (hout : ∀ z ∈ q.support, z ∉ H.carrier)
    (heven : Even q.length) (hpos : 0 < q.length)
    (a b d e : H.carrier)
    (haA : H.bag a ∈ A) (haB : H.bag a ∉ B) (hua : G.Adj u a)
    (hbB : H.bag b ∈ B) (hbA : H.bag b ∉ A) (hvb : G.Adj v b)
    (hd : H.bag d ∉ A ∪ B) (he : H.bag e ∉ A ∪ B)
    (had : G.Adj a d) (hde : G.Adj d e) (heb : G.Adj e b)
    (hae : ¬G.Adj a e) (hdb : ¬G.Adj d b) : False := by
  have tips := h.endAttachments hout a b haB hua hbA hvb
  have hab : a.val ≠ b.val := core_ne_of_bag_ne (fun hh => hbA (hh ▸ haA))
  have habN := tips.nonadjacent_of_even hq hG heven hpos
  have hdbne : d.val ≠ b.val := core_ne_of_bag_ne (fun hh =>
    hd (Finset.mem_union.mpr (Or.inr (hh.symm ▸ hbB))))
  have heane : e.val ≠ a.val := core_ne_of_bag_ne (fun hh =>
    he (Finset.mem_union.mpr (Or.inl (hh.symm ▸ haA))))
  have hodd := tips.odd_of_three_edge_closure hq hG hab habN d e
    (fun hz => hout d hz d.property) (fun hz => hout e hz e.property)
    had.ne.symm hdbne heane heb.ne had hde heb hae hdb
    (h.miss_all d hd) (h.miss_all e he)
  exact (Nat.not_even_iff_odd.mpr hodd) heven

private theorem standard_opposites : ∀ r : Fin 7,
    HeptaOpposite (r - 2) (r + 1) ∧ HeptaOpposite (r - 1) (r + 2) := by decide

theorem no_standard_closure (h : H.PathLabelEnds q A B)
    (hG : OddHoleFree G) (hq : InducedWalk q)
    (hout : ∀ z ∈ q.support, z ∉ H.carrier)
    (heven : Even q.length) (hpos : 0 < q.length) (r : Fin 7)
    (haA : r - 2 ∈ A) (haB : r - 2 ∉ B) (hbB : r + 2 ∈ B) (hbA : r + 2 ∉ A)
    (hd : r - 1 ∉ A ∪ B) (he : r + 1 ∉ A ∪ B) : False := by
  obtain ⟨a, ha, hua⟩ := h.left_meets _ haA haB
  obtain ⟨b, hb, hvb⟩ := h.right_meets _ hbB hbA
  obtain ⟨d, e, hdB, heB, had, hde, heb⟩ := H.axioms.three_edge_path r a b ha hb
  exact h.no_three_edge_closure hG hq hout heven hpos a b d e
    (by simpa only [ha] using haA) (by simpa only [ha] using haB) hua
    (by simpa only [hb] using hbB) (by simpa only [hb] using hbA) hvb
    (by simpa only [hdB] using hd) (by simpa only [heB] using he)
    had hde heb
    (H.axioms.nonadjacent_of_opposite a e (by simpa only [ha, heB] using (standard_opposites r).1))
    (H.axioms.nonadjacent_of_opposite d b (by simpa only [hdB, hb] using (standard_opposites r).2))

/-- The exact alternative needed for the unbounded path induction. -/
theorem tail_of_nonconsecutive (h : H.PathLabelEnds q A B)
    (hG : OddHoleFree G) (hq : InducedWalk q)
    (hout : ∀ z ∈ q.support, z ∉ H.carrier) (hpos : 0 < q.length)
    (hA : HeptaConsecutiveSet A) (hB : HeptaConsecutiveSet B)
    (hU : ¬HeptaConsecutiveSet (A ∪ B)) :
    ∃ t, H.IsTail t q ∨ H.IsTail t q.reverse := by
  have heven := h.even_length_of_nonconsecutive hG hq hout hA hB hU
  have hevenR : Even q.reverse.length := by simpa using heven
  have hposR : 0 < q.reverse.length := by simpa using hpos
  have houtR : ∀ z ∈ q.reverse.support, z ∉ H.carrier := by
    intro z hz
    exact hout z (by simpa using hz)
  obtain ⟨ex, hexD, hexC⟩ := H.axioms.exceptional_index
  obtain ⟨w, hw⟩ := hepta_even_witness A B ex hA hB hU
  cases w with
  | edge ia ib =>
    rcases hw with ⟨haA, haB, hbB, hbA, hab⟩
    obtain ⟨a, ha, hua⟩ := h.left_meets _ haA haB
    obtain ⟨b, hb, hvb⟩ := h.right_meets _ hbB hbA
    have tips := h.endAttachments hout a b (by simpa only [ha] using haB) hua
      (by simpa only [hb] using hbA) hvb
    exact (tips.nonadjacent_of_even hq hG heven hpos
      (forced_complete hexD hexC hab a b ha hb)).elim
  | standard r rev =>
    cases rev with
    | false =>
      rcases hw with ⟨haA, haB, hbB, hbA, hd, he⟩
      exact (h.no_standard_closure hG hq hout heven hpos r haA haB hbB hbA hd he).elim
    | true =>
      rcases hw with ⟨haA, haB, hbB, hbA, hd, he⟩
      exact (h.reverse.no_standard_closure hG hq.reverse houtR hevenR hposR r
        hbB hbA haA haB (by simpa only [Finset.union_comm] using hd)
        (by simpa only [Finset.union_comm] using he)).elim
  | forcedPath ia ib id ie =>
    rcases hw with ⟨haA, haB, hbB, hbA, hd, he, had, hde, heb, hae, hdb⟩
    obtain ⟨a, ha, hua⟩ := h.left_meets _ haA haB
    obtain ⟨b, hb, hvb⟩ := h.right_meets _ hbB hbA
    obtain ⟨d, hdB⟩ := H.axioms.bag_surjective id
    obtain ⟨e, heB, hdeG⟩ := (H.axioms.linked_of_near id ie hde).1 d hdB
    have hadG : G.Adj a d := forced_complete hexD hexC had a d ha hdB
    have hebG : G.Adj e b := forced_complete hexD hexC heb e b heB hb
    exact (h.no_three_edge_closure hG hq hout heven hpos a b d e
      (by simpa only [ha] using haA) (by simpa only [ha] using haB) hua
      (by simpa only [hb] using hbB) (by simpa only [hb] using hbA) hvb
      (by simpa only [hdB] using hd) (by simpa only [heB] using he)
      hadG hdeG hebG
      (H.axioms.nonadjacent_of_opposite a e (by simpa only [ha, heB] using hae))
      (H.axioms.nonadjacent_of_opposite d b (by simpa only [hdB, hb] using hdb))).elim
  | tail t r rev =>
    cases rev with
    | false => exact ⟨t, Or.inl ((h.skeleton_of_shape hq hout heven hw).toTail hG hpos)⟩
    | true => exact ⟨t, Or.inr ((h.reverse.skeleton_of_shape hq.reverse houtR hevenR hw).toTail hG hposR)⟩

end PathLabelEnds
end HeptagramBagSystem
end TwoP3
