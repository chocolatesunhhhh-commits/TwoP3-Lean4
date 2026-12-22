import TwoP3Formal.T11ConnectedAttachments

/-! Connectivity and short paths after deleting vertices in at most three bags. -/
namespace TwoP3
open SimpleGraph

private theorem T11_degree_six : ∀ i : Fin 11,
    (Finset.univ.filter (fun j => T11.Adj i j)).card = 6 := by
  decide +kernel

private theorem T11_common_neighbors_ge_four : ∀ i j : Fin 11,
    i ≠ j → ¬T11.Adj i j →
      4 ≤ (Finset.univ.filter (fun k => T11.Adj i k ∧ T11.Adj k j)).card := by
  decide +kernel

/-- Every bag has a neighbor outside any three prescribed bag labels. -/
theorem T11_neighbor_avoiding_three (D : Finset (Fin 11)) (hD : D.card ≤ 3)
    (i : Fin 11) : ∃ j, j ∉ D ∧ T11.Adj i j := by
  classical
  have hcard : D.card < (Finset.univ.filter (fun j => T11.Adj i j)).card := by
    rw [T11_degree_six]
    omega
  obtain ⟨j, hj, hjD⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcard
  exact ⟨j, hjD, (Finset.mem_filter.mp hj).2⟩

/-- Any two bag labels are adjacent or have a common neighbor outside three
prescribed labels. This also covers equal labels. -/
theorem T11_adj_or_common_neighbor_avoiding_three (D : Finset (Fin 11))
    (hD : D.card ≤ 3) (i j : Fin 11) :
    T11.Adj i j ∨ ∃ k, k ∉ D ∧ T11.Adj i k ∧ T11.Adj k j := by
  classical
  by_cases hij : T11.Adj i j
  · exact Or.inl hij
  · right
    by_cases heq : i = j
    · subst j
      obtain ⟨k, hk, hik⟩ := T11_neighbor_avoiding_three D hD i
      exact ⟨k, hk, hik, hik.symm⟩
    · have hfour := T11_common_neighbors_ge_four i j heq hij
      have hcard : D.card < (Finset.univ.filter (fun k => T11.Adj i k ∧ T11.Adj k j)).card :=
        by omega
      obtain ⟨k, hk, hkD⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcard
      exact ⟨k, hkD, (Finset.mem_filter.mp hk).2⟩

namespace T11BagSystem
variable {V : Type*} {G : SimpleGraph V}

/-- A deletion covered by three labels leaves a neighbor of every core vertex. -/
theorem exists_neighbor_outside_of_label_cover (S : T11BagSystem G)
    (N : Set V) (D : Finset (Fin 11)) (hD : D.card ≤ 3)
    (hN : ∀ a : S.carrier, a.val ∈ N → S.bag a ∈ D) (a : S.carrier) :
    ∃ b : S.carrier, b.val ∉ N ∧ G.Adj a b := by
  obtain ⟨j, hjD, haj⟩ := T11_neighbor_avoiding_three D hD (S.bag a)
  obtain ⟨b, hb⟩ := S.surjective j
  refine ⟨b, ?_, (S.adj_iff a b).mpr (by simpa only [hb] using haj)⟩
  intro hbN
  exact hjD (hb ▸ hN b hbN)

/-- Same-bag pairs have a common neighbor outside three touched bags. -/
theorem same_bag_common_neighbor_outside (S : T11BagSystem G)
    (N : Set V) (D : Finset (Fin 11)) (hD : D.card ≤ 3)
    (hN : ∀ a : S.carrier, a.val ∈ N → S.bag a ∈ D)
    {a b : S.carrier} (hab : S.bag a = S.bag b) :
    ∃ c : S.carrier, c.val ∉ N ∧ G.Adj a c ∧ G.Adj b c := by
  obtain ⟨c, hc, hac⟩ := S.exists_neighbor_outside_of_label_cover N D hD hN a
  refine ⟨c, hc, hac, (S.adj_iff b c).mpr ?_⟩
  rw [← hab]
  exact (S.adj_iff a c).mp hac

/-- Removing vertices from at most three bags leaves the entire core
connected, including when some bags are only partially deleted. -/
theorem connected_remainder_of_label_cover (S : T11BagSystem G)
    (N : Set V) (D : Finset (Fin 11)) (hD : D.card ≤ 3)
    (hN : ∀ a : S.carrier, a.val ∈ N → S.bag a ∈ D) :
    (G.induce (S.carrier \ N)).Connected := by
  obtain ⟨a, _⟩ := S.surjective 0
  obtain ⟨b, hbN, _⟩ := S.exists_neighbor_outside_of_label_cover N D hD hN a
  letI : Nonempty (S.carrier \ N : Set V) := ⟨⟨b.val, b.property, hbN⟩⟩
  constructor
  intro x y
  let a : S.carrier := ⟨x.val, x.property.1⟩
  let b : S.carrier := ⟨y.val, y.property.1⟩
  rcases T11_adj_or_common_neighbor_avoiding_three D hD (S.bag a) (S.bag b) with
    hab | ⟨k, hkD, hak, hkb⟩
  · exact (show (G.induce (S.carrier \ N)).Adj x y from (S.adj_iff a b).mpr hab).reachable
  · obtain ⟨c, hc⟩ := S.surjective k
    have hcN : c.val ∉ N := fun h => hkD (hc ▸ hN c h)
    let z : (S.carrier \ N : Set V) := ⟨c.val, c.property, hcN⟩
    have hxz : (G.induce (S.carrier \ N)).Adj x z :=
      (S.adj_iff a c).mpr (by simpa only [hc] using hak)
    have hzy : (G.induce (S.carrier \ N)).Adj z y :=
      (S.adj_iff c b).mpr (by simpa only [hc] using hkb)
    exact hxz.reachable.trans hzy.reachable

/-- Connected attachments supply the label cover needed for connectivity. -/
theorem connected_remainder_of_external_region (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal) (X N : Set V)
    (hconn : (G.induce X).Preconnected)
    (hout : ∀ z ∈ X, z ∉ S.carrier ∧ z ∉ S.completeSet)
    (hN : ∀ a : S.carrier, a.val ∈ N → ∃ x ∈ X, G.Adj x a) :
    (G.induce (S.carrier \ N)).Connected := by
  apply S.connected_remainder_of_label_cover N (S.neighborLabels X)
    (S.connected_neighborLabels_card_le_three hG hmax X hconn hout)
  intro a ha
  exact (S.mem_neighborLabels X _).mpr ⟨a, rfl, hN a ha⟩

end T11BagSystem
end TwoP3
