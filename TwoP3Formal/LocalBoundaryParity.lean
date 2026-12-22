import TwoP3Formal.CentralBoundaryComplete

/-! Same-part path parity used for the local harmonious boundary. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- An induced path containing a vertex adjacent to both ends has length two. -/
theorem InducedWalk.length_two_of_common_in_support {u v z : V} {p : G.Walk u v}
    (hp : InducedWalk p) (hz : z ∈ p.support) (huz : G.Adj u z) (hvz : G.Adj v z) :
    p.length = 2 := by
  obtain ⟨k, hkz, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  have h1 := hp.2 0 k (Nat.zero_le _) hkl
    (by simpa only [SimpleGraph.Walk.getVert_zero, hkz] using huz)
  have h2 := hp.2 p.length k le_rfl hkl
    (by simpa only [SimpleGraph.Walk.getVert_length, hkz] using hvz)
  omega

namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

private theorem opposite_near_side : ∀ t f i : Fin 7,
    (f = t - 2 ∨ f = t + 2) → (i = t - 3 ∨ i = t + 3) → HeptaNear i f := by decide

/-- Same-bag opposite boundary paths through D are even. The proof uses an
actual exterior two- or four-edge path, with central boundary vertices excluded
from the interior by the path-meets-type theorem. -/
theorem opposite_boundary_paths_even (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (D : Set V) (hDW : D ⊆ H.carrierᶜ) (t f : Fin 7)
    (hf : f = t - 2 ∨ f = t + 2)
    (hmissF : ∀ c : H.carrier, H.bag c = f → ∀ x ∈ D, ¬G.Adj c.val x)
    (hcentral : ∃ z : H.carrier, H.bag z = t ∧ ∃ x ∈ D, G.Adj x z)
    (hcentralF : ∀ z : H.carrier, H.bag z = t → (∃ x ∈ D, G.Adj x z) →
      ∀ c : H.carrier, H.bag c = f → G.Adj z c)
    (hfull : ∀ v ∈ D, H.IsVVertex t v → ∀ a : H.carrier,
      (H.bag a = t - 3 ∨ H.bag a = t + 3) → (∃ x ∈ D, G.Adj x a) → G.Adj v a)
    (hhit : H.OppositeBoundaryPathHits D t)
    (a b : H.carrier) (ha : H.bag a = t - 3 ∨ H.bag a = t + 3)
    (habag : H.bag a = H.bag b)
    (haD : ∃ x ∈ D, G.Adj x a) (hbD : ∃ x ∈ D, G.Adj x b)
    (q : G.Walk a.val b.val) (hq : InducedWalk q) (hqD : InteriorIn q D) : Even q.length := by
  classical
  by_cases hzero : q.length = 0
  · simp [hzero]
  have habN : ¬G.Adj a b := H.axioms.same_bag_nonadjacent a b habag
  have hlen : 2 ≤ q.length := by
    have hne1 : q.length ≠ 1 := fun h => habN (q.adj_of_length_eq_one h)
    omega
  have hb : H.bag b = t - 3 ∨ H.bag b = t + 3 := habag ▸ ha
  by_cases hP : ∃ k, 0 < k ∧ k < q.length ∧ H.IsVVertex t (q.getVert k)
  · obtain ⟨k, hk0, hkl, hkP⟩ := hP
    have hka := hfull _ (hqD k hk0 hkl) hkP a ha haD
    have hkb := hfull _ (hqD k hk0 hkl) hkP b hb hbD
    rw [hq.length_two_of_common_in_support (q.getVert_mem_support k) hka.symm hkb.symm]
    decide
  have hI := pathInterior_connected q hlen
  have hID : pathInterior q ⊆ D := by
    rintro z ⟨k, hk0, hkl, hkz⟩
    exact hkz ▸ hqD k hk0 hkl
  have hfree : ∀ z ∈ pathInterior q, ¬H.IsVVertex t z := by
    rintro z ⟨k, hk0, hkl, hkz⟩ hz
    exact hP ⟨k, hk0, hkl, hkz.symm ▸ hz⟩
  have haI : ∃ x ∈ pathInterior q, G.Adj x a := by
    refine ⟨q.getVert 1, ⟨1, by omega, by omega, rfl⟩, ?_⟩
    simpa only [SimpleGraph.Walk.getVert_zero] using (q.adj_getVert_succ (i := 0) (by omega)).symm
  have hcentralMiss (z : H.carrier) (hz : H.bag z = t) :
      ∀ k, 0 < k → k < q.length → ¬G.Adj z.val (q.getVert k) := by
    intro k hk0 hkl hzk
    exact hhit.no_type_free_region hI.preconnected hID hfree z a hz ha
      ⟨q.getVert k, ⟨k, hk0, hkl, rfl⟩, hzk.symm⟩ haI
  have hnotmem (c : H.carrier) (hca : H.bag c ≠ H.bag a) (hcb : H.bag c ≠ H.bag b) :
      c.val ∉ q.support :=
    not_mem_support_of_interior_in hDW q hqD c.property
      (fun he => hca (congrArg H.bag (Subtype.ext he)))
      (fun he => hcb (congrArg H.bag (Subtype.ext he)))
  have haf : HeptaNear (H.bag a) f := opposite_near_side t f _ hf ha
  have hbf : HeptaNear (H.bag b) f := opposite_near_side t f _ hf hb
  by_cases hc : ∃ c : H.carrier, H.bag c = f ∧ G.Adj a c ∧ G.Adj b c
  · obtain ⟨c, hc, hac, hbc⟩ := hc
    exact hG.even_of_external_common_neighbor q hq habN c
      (hnotmem c (by simpa only [hc] using haf.ne.symm) (by simpa only [hc] using hbf.ne.symm))
      hac.symm hbc.symm (fun k hk0 hkl => hmissF c hc _ (hqD k hk0 hkl))
  · obtain ⟨u, hu, hau⟩ := (H.axioms.linked_of_near (H.bag a) f haf).1 a rfl
    obtain ⟨v, hv, hbv⟩ := (H.axioms.linked_of_near (H.bag b) f hbf).1 b rfl
    obtain ⟨z, hz, hzD⟩ := hcentral
    have hza : HeptaOpposite (H.bag z) (H.bag a) := by
      rw [hz]
      rcases ha with ha | ha <;> rw [ha] <;> fin_cases t <;> decide
    have hzb : HeptaOpposite (H.bag z) (H.bag b) := by simpa only [← habag] using hza
    have huz : G.Adj u z := (hcentralF z hz hzD u hu).symm
    have hzv : G.Adj z v := hcentralF z hz hzD v hv
    have hub : ¬G.Adj u b := fun hh => hc ⟨u, hu, hau, hh.symm⟩
    have hva : ¬G.Adj v a := fun hh => hc ⟨v, hv, hh.symm, hbv⟩
    exact hG.even_of_external_four_edge_closure q hq u z v
      (hnotmem u (by simpa only [hu] using haf.ne.symm) (by simpa only [hu] using hbf.ne.symm))
      (hnotmem z hza.ne hzb.ne)
      (hnotmem v (by simpa only [hv] using haf.ne.symm) (by simpa only [hv] using hbf.ne.symm))
      hau huz hzv hbv.symm hub
      (H.axioms.same_bag_nonadjacent u v (hu.trans hv.symm))
      (H.axioms.nonadjacent_of_opposite z a hza) (H.axioms.nonadjacent_of_opposite z b hzb) hva
      (fun k hk0 hkl => hmissF u hu _ (hqD k hk0 hkl))
      (hcentralMiss z hz)
      (fun k hk0 hkl => hmissF v hv _ (hqD k hk0 hkl))

private theorem consecutive_gap_forced : ∀ r e : Fin 7,
    FullHeptagram.ForcedComplete e r (r + 1) ∨
      FullHeptagram.ForcedComplete e (r + 1) (r + 3) := by decide +kernel

/-- The extra same-bag case in the one-type configuration: two suitably
spaced missing bags supply an even exterior closure. -/
theorem same_bag_paths_even_of_two_missing (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (D : Set V) (hDW : D ⊆ H.carrierᶜ) (r : Fin 7)
    (hmiss : ∀ c : H.carrier, (H.bag c = r + 1 ∨ H.bag c = r + 3) →
      ∀ x ∈ D, ¬G.Adj c.val x)
    (a b : H.carrier) (ha : H.bag a = r) (hb : H.bag b = r)
    (q : G.Walk a.val b.val) (hq : InducedWalk q) (hqD : InteriorIn q D) : Even q.length := by
  classical
  have habN : ¬G.Adj a b := H.axioms.same_bag_nonadjacent a b (ha.trans hb.symm)
  have hnotmem (c : H.carrier) (hc : H.bag c = r + 1 ∨ H.bag c = r + 3) : c.val ∉ q.support := by
    apply not_mem_support_of_interior_in hDW q hqD c.property
    · intro he
      have hcb := congrArg H.bag (Subtype.ext he)
      rw [ha] at hcb
      rcases hc with hc | hc <;> rw [hc] at hcb <;> fin_cases r <;> contradiction
    · intro he
      have hcb := congrArg H.bag (Subtype.ext he)
      rw [hb] at hcb
      rcases hc with hc | hc <;> rw [hc] at hcb <;> fin_cases r <;> contradiction
  by_cases hc : ∃ c : H.carrier, H.bag c = r + 1 ∧ G.Adj a c ∧ G.Adj b c
  · obtain ⟨c, hc, hac, hbc⟩ := hc
    exact hG.even_of_external_common_neighbor q hq habN c (hnotmem c (Or.inl hc))
      hac.symm hbc.symm (fun k hk0 hkl => hmiss c (Or.inl hc) _ (hqD k hk0 hkl))
  · obtain ⟨u, hu, hau⟩ := (H.axioms.linked_consecutive r).1 a ha
    obtain ⟨v, hv, hbv⟩ := (H.axioms.linked_consecutive r).1 b hb
    have hnot : ¬BagsComplete (G.induce H.carrier) H.bag r (r + 1) :=
      fun h => hc ⟨u, hu, hau, h b u hb hu⟩
    have hcomp := H.axioms.complete_transfer r (r + 1) (r + 1) (r + 3) hnot
      (consecutive_gap_forced r)
    obtain ⟨z, hz⟩ := H.axioms.bag_surjective (r + 3)
    have hza : ¬G.Adj z a := fun h => H.axioms.opposite_nonadjacent a z (by rw [hz, ha]) h.symm
    have hzb : ¬G.Adj z b := fun h => H.axioms.opposite_nonadjacent b z (by rw [hz, hb]) h.symm
    exact hG.even_of_external_four_edge_closure q hq u z v
      (hnotmem u (Or.inl hu)) (hnotmem z (Or.inr hz)) (hnotmem v (Or.inl hv))
      hau (hcomp u z hu hz) (hcomp v z hv hz).symm hbv.symm
      (fun h => hc ⟨u, hu, hau, h.symm⟩)
      (H.axioms.same_bag_nonadjacent u v (hu.trans hv.symm)) hza hzb
      (fun h => hc ⟨v, hv, h.symm, hbv⟩)
      (fun k hk0 hkl => hmiss u (Or.inl hu) _ (hqD k hk0 hkl))
      (fun k hk0 hkl => hmiss z (Or.inr hz) _ (hqD k hk0 hkl))
      (fun k hk0 hkl => hmiss v (Or.inl hv) _ (hqD k hk0 hkl))

/-- Stable parts of the complete-to-core set have even paths through any
region missing a core bag. -/
theorem complete_vertex_paths_even_of_missing_bag (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (D : Set V) (hDW : D ⊆ H.carrierᶜ) (r : Fin 7)
    (hmiss : ∀ c : H.carrier, H.bag c = r → ∀ x ∈ D, ¬G.Adj c.val x)
    {a b : V} (ha : H.IsCompleteVertex a) (hb : H.IsCompleteVertex b) (hab : ¬G.Adj a b)
    (q : G.Walk a b) (hq : InducedWalk q) (hqD : InteriorIn q D) : Even q.length := by
  obtain ⟨c, hc⟩ := H.axioms.bag_surjective r
  have hca : G.Adj c.val a := (ha c).symm
  have hcb : G.Adj c.val b := (hb c).symm
  exact hG.even_of_external_common_neighbor q hq hab c
    (not_mem_support_of_interior_in hDW q hqD c.property hca.ne hcb.ne) hca hcb
    (fun k hk0 hkl => hmiss c hc _ (hqD k hk0 hkl))

end HeptagramBagSystem
end TwoP3
