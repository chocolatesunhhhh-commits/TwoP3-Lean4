import TwoP3Formal.HeptagramComponentParity
import TwoP3Formal.HeptagramRelabel
import TwoP3Formal.TailNeighborhood
import TwoP3Formal.ConsecutiveComplete
import TwoP3Formal.VTwoStepParity

/-! Neighborhood completeness for components containing V-vertices. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- The consecutive-boundary argument only needs three specified missing bags;
the component may also meet the central bag of a tail. -/
theorem FullHeptagram.component_consecutive_neighbors_complete_of_missing
    {W D : Set V} {b : W → Fin 7}
    (h : FullHeptagram (G.induce W) b) (hG : OddHoleFree G)
    (hDW : D ⊆ Wᶜ) (hD : (G.induce D).Preconnected)
    (M : Fin 7 → Prop) (r : Fin 7)
    (h3 : M (r + 3)) (h5 : M (r + 5)) (h2or6 : M (r + 2) ∨ M (r + 6))
    (hmissing : ∀ w : W, M (b w) → ∀ x ∈ D, ¬G.Adj w.val x)
    (u v : W) (huD : ∃ x ∈ D, G.Adj u.val x) (hvD : ∃ x ∈ D, G.Adj v.val x)
    (hu : b u = r) (hv : b v = r + 1) : G.Adj u.val v.val := by
  classical
  by_contra hnAdj
  obtain ⟨q, hq, hqD⟩ := induced_path_through_connected D hD huD hvD
  have hmiss (w : W) (hw : M (b w)) :
      ∀ i, 0 < i → i < q.length → ¬G.Adj w.val (q.getVert i) := by
    intro i hi0 hil hadj
    exact hmissing w hw _ (hqD i hi0 hil) hadj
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

/-- The four permitted bag positions in the one-type component conclusion. -/
def TailFourBagSupport (t r i : Fin 7) : Prop :=
  i = t ∨ i = t - 3 ∨ i = t + 3 ∨ i = r

instance (t r i : Fin 7) : Decidable (TailFourBagSupport t r i) := by
  unfold TailFourBagSupport
  infer_instance

private theorem four_bag_missing : ∀ t r : Fin 7, (r = t - 2 ∨ r = t + 2) →
    ¬TailFourBagSupport t r ((t + 3) + 3) ∧
    ¬TailFourBagSupport t r ((t + 3) + 5) ∧
    (¬TailFourBagSupport t r ((t + 3) + 2) ∨
      ¬TailFourBagSupport t r ((t + 3) + 6)) := by
  decide +kernel

namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- The two opposite-to-type boundary parts are complete for a connected
component with the four-bag support of the one-type component lemma. -/
theorem opposite_boundary_complete_of_four_bag_support (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (D : Set V) (hD : (G.induce D).Preconnected)
    (hDW : D ⊆ H.carrierᶜ) (t r : Fin 7) (hr : r = t - 2 ∨ r = t + 2)
    (hconf : ∀ w : H.carrier, (∃ x ∈ D, G.Adj x w) → TailFourBagSupport t r (H.bag w))
    (a b : H.carrier) (ha : H.bag a = t - 3) (hb : H.bag b = t + 3)
    (haD : ∃ x ∈ D, G.Adj x a) (hbD : ∃ x ∈ D, G.Adj x b) : G.Adj a b := by
  obtain ⟨h3, h5, h2or6⟩ := four_bag_missing t r hr
  apply (H.axioms.component_consecutive_neighbors_complete_of_missing hG hDW hD
    (fun i => ¬TailFourBagSupport t r i) (t + 3) h3 h5 h2or6
    (fun w hw x hx hwx => hw (hconf w ⟨x, hx, hwx.symm⟩))
    b a ?_ ?_ hb ?_).symm
  · obtain ⟨x, hx, hxb⟩ := hbD
    exact ⟨x, hx, hxb.symm⟩
  · obtain ⟨x, hx, hxa⟩ := haD
    exact ⟨x, hx, hxa.symm⟩
  · rw [ha]
    fin_cases t <;> decide

/-- Tail condition (5) upgrades completeness between the two boundary parts
to completeness from every V-vertex of the specified type. -/
theorem IsVVertex.complete_opposite_boundary {D : Set V} {t : Fin 7} {p : V}
    (hp : H.IsVVertex t p) (hpD : p ∈ D)
    (hboundary : ∀ a b : H.carrier, H.bag a = t - 3 → H.bag b = t + 3 →
      (∃ x ∈ D, G.Adj x a) → (∃ x ∈ D, G.Adj x b) → G.Adj a b)
    (w : H.carrier) (hw : H.bag w = t - 3 ∨ H.bag w = t + 3)
    (hwD : ∃ x ∈ D, G.Adj x w) : G.Adj p w := by
  obtain ⟨v, q, hq⟩ := hp
  by_contra hpw
  rcases hw with hw | hw
  · obtain ⟨b, hb, hpb⟩ := hq.first_plus
    exact hq.plus_misses_minus b w hb hpb hw hpw
      (hboundary w b hw hb hwD ⟨p, hpD, hpb⟩).symm
  · obtain ⟨a, ha, hpa⟩ := hq.first_minus
    exact hq.minus_misses_plus a w ha hpa hw hpw
      (hboundary a w ha hw ⟨p, hpD, hpa⟩ hwD)

/-- The one-type case of Lemma n7.7, with its preceding four-bag support
conclusion made explicit. -/
theorem complete_opposite_boundary_of_four_bag_support (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (D : Set V) (hD : (G.induce D).Preconnected)
    (hDW : D ⊆ H.carrierᶜ) (t r : Fin 7) (hr : r = t - 2 ∨ r = t + 2)
    (hconf : ∀ w : H.carrier, (∃ x ∈ D, G.Adj x w) → TailFourBagSupport t r (H.bag w))
    {p : V} (hp : H.IsVVertex t p) (hpD : p ∈ D)
    (w : H.carrier) (hw : H.bag w = t - 3 ∨ H.bag w = t + 3)
    (hwD : ∃ x ∈ D, G.Adj x w) : G.Adj p w :=
  hp.complete_opposite_boundary hpD
    (H.opposite_boundary_complete_of_four_bag_support hG D hD hDW t r hr hconf) w hw hwD

/-- Same-type V-vertices in the component have identical opposite neighborhoods. -/
theorem same_type_opposite_neighborhood_of_four_bag_support (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (D : Set V) (hD : (G.induce D).Preconnected)
    (hDW : D ⊆ H.carrierᶜ) (t r : Fin 7) (hr : r = t - 2 ∨ r = t + 2)
    (hconf : ∀ w : H.carrier, (∃ x ∈ D, G.Adj x w) → TailFourBagSupport t r (H.bag w))
    {p q : V} (hp : H.IsVVertex t p) (hq : H.IsVVertex t q) (hpD : p ∈ D) (hqD : q ∈ D)
    (w : H.carrier) (hw : H.bag w = t - 3 ∨ H.bag w = t + 3) :
    G.Adj p w ↔ G.Adj q w := by
  constructor
  · intro hpw
    exact H.complete_opposite_boundary_of_four_bag_support hG D hD hDW t r hr hconf
      hq hqD w hw ⟨p, hpD, hpw⟩
  · intro hqw
    exact H.complete_opposite_boundary_of_four_bag_support hG D hD hDW t r hr hconf
      hp hpD w hw ⟨q, hqD, hqw⟩

/-- Completeness to either whole opposite bag propagates to the other bag
using linkedness and the tail nonneighbor condition. -/
theorem IsTail.complete_opposites_of_complete_minus {t : Fin 7} {u v : V} {p : G.Walk u v}
    (hp : H.IsTail t p) (hfull : ∀ a : H.carrier, H.bag a = t - 3 → G.Adj u a) :
    ∀ a : H.carrier, (H.bag a = t - 3 ∨ H.bag a = t + 3) → G.Adj u a := by
  intro a ha
  rcases ha with ha | ha
  · exact hfull a ha
  · obtain ⟨b, hb, hab⟩ := (H.axioms.linked_consecutive (t + 3)).1 a ha
    have hb' : H.bag b = t - 3 := by rw [hb]; fin_cases t <;> decide
    by_contra hua
    exact hp.minus_misses_plus b a hb' (hfull b hb') ha hua hab.symm

theorem IsTail.complete_opposites_of_complete_plus {t : Fin 7} {u v : V} {p : G.Walk u v}
    (hp : H.IsTail t p) (hfull : ∀ a : H.carrier, H.bag a = t + 3 → G.Adj u a) :
    ∀ a : H.carrier, (H.bag a = t - 3 ∨ H.bag a = t + 3) → G.Adj u a := by
  intro a ha
  rcases ha with ha | ha
  · obtain ⟨b, hb, hba⟩ := (H.axioms.linked_consecutive (t + 3)).2 a
      (by rw [ha]; fin_cases t <;> decide)
    by_contra hua
    exact hp.plus_misses_minus b a hb (hfull b hb) ha hua hba
  · exact hfull a ha

/-- The two-type case of Lemma n7.7 gives completeness to the entire opposite
bags, stronger than completeness to the component boundary. -/
theorem IsVVertex.complete_opposites_of_consecutive_type {t : Fin 7} {u v : V}
    (hu : H.IsVVertex t u) (hv : H.IsVVertex (t + 1) v ∨ H.IsVVertex (t - 1) v)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction) :
    ∀ a : H.carrier, (H.bag a = t - 3 ∨ H.bag a = t + 3) → G.Adj u a := by
  rcases hv with hv | hv
  · have hcomplete := (consecutive_V_adjacent_complete hu hv hG hT hmax hconf hblock).2
    obtain ⟨v', p, hp⟩ := hu
    exact hp.complete_opposites_of_complete_minus (fun a ha => (hcomplete a ha).1)
  · have hu' : H.IsVVertex ((t - 1) + 1) u := by simpa using hu
    have hcomplete := (consecutive_V_adjacent_complete hv hu' hG hT hmax hconf hblock).2
    obtain ⟨v', p, hp⟩ := hu
    apply hp.complete_opposites_of_complete_plus
    intro a ha
    exact (hcomplete a (by rw [ha]; fin_cases t <;> decide)).2

end HeptagramBagSystem

end TwoP3
