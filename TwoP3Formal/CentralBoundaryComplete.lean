import TwoP3Formal.ComponentTypeNeighborhoods
import TwoP3Formal.PathObstructionTheorem

/-! The central boundary completeness claim in the component coloring proof. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- The path-meeting part of the preceding component-support lemma. -/
def OppositeBoundaryPathHits (H : HeptagramBagSystem G) (D : Set V) (i : Fin 7) : Prop :=
  ∀ a b : H.carrier, H.bag a = i → (∃ x ∈ D, G.Adj x a) →
    (H.bag b = i - 3 ∨ H.bag b = i + 3) → (∃ x ∈ D, G.Adj x b) →
    ∀ p : G.Walk a.val b.val, InducedWalk p → InteriorIn p D →
      ∃ k, 0 < k ∧ k < p.length ∧ H.IsVVertex i (p.getVert k)

private theorem singleton_connected (v : V) : (G.induce ({v} : Set V)).Connected := by
  refine { preconnected := ?_, nonempty := ⟨⟨v, rfl⟩⟩ }
  intro a b
  have ha : a.val = v := a.property
  have hb : b.val = v := b.property
  have heq : a = b := Subtype.ext (ha.trans hb.symm)
  subst b
  exact SimpleGraph.Reachable.refl a

/-- A connected region avoiding the specified type cannot join the central
boundary to either opposite boundary part. -/
theorem OppositeBoundaryPathHits.no_type_free_region {D Y : Set V} {i : Fin 7}
    (hhit : H.OppositeBoundaryPathHits D i) (hY : (G.induce Y).Preconnected)
    (hYD : Y ⊆ D) (hfree : ∀ z ∈ Y, ¬H.IsVVertex i z)
    (a b : H.carrier) (ha : H.bag a = i)
    (hb : H.bag b = i - 3 ∨ H.bag b = i + 3)
    (haY : ∃ x ∈ Y, G.Adj x a) (hbY : ∃ x ∈ Y, G.Adj x b) : False := by
  have haY' : ∃ x ∈ Y, G.Adj a.val x := by
    obtain ⟨x, hx, hxa⟩ := haY
    exact ⟨x, hx, hxa.symm⟩
  have hbY' : ∃ x ∈ Y, G.Adj b.val x := by
    obtain ⟨x, hx, hxb⟩ := hbY
    exact ⟨x, hx, hxb.symm⟩
  obtain ⟨p, hp, hpY⟩ := induced_path_through_connected Y hY haY' hbY'
  have haD : ∃ x ∈ D, G.Adj x a := by
    obtain ⟨x, hx, hxa⟩ := haY
    exact ⟨x, hYD hx, hxa⟩
  have hbD : ∃ x ∈ D, G.Adj x b := by
    obtain ⟨x, hx, hxb⟩ := hbY
    exact ⟨x, hYD hx, hxb⟩
  obtain ⟨k, hk0, hkl, hki⟩ := hhit a b ha haD hb hbD p hp
    (fun k hk0 hkl => hYD (hpY k hk0 hkl))
  exact hfree _ (hpY k hk0 hkl) hki

/-- Under the one-type or consecutive-type alternatives, any other V-type
sees a shared opposite boundary bag of the specified type. -/
theorem other_type_sees_opposite_boundary (H : HeptagramBagSystem G)
    (D : Set V) (i : Fin 7) (hex : ∃ u ∈ D, H.IsVVertex i u)
    (htypes : ∀ v ∈ D, ∀ j, H.IsVVertex j v → j = i ∨ j = i + 1 ∨ j = i - 1)
    (hfull : ∀ j : Fin 7, ∀ v ∈ D, H.IsVVertex j v → ∀ a : H.carrier,
      (H.bag a = j - 3 ∨ H.bag a = j + 3) → (∃ x ∈ D, G.Adj x a) → G.Adj v a)
    {v : V} (hvD : v ∈ D) (hv : ∃ j, H.IsVVertex j v) (hvi : ¬H.IsVVertex i v) :
    ∃ b : H.carrier, (H.bag b = i - 3 ∨ H.bag b = i + 3) ∧
      (∃ x ∈ D, G.Adj x b) ∧ G.Adj v b := by
  obtain ⟨j, hvj⟩ := hv
  obtain ⟨u, huD, uend, q, hq⟩ := hex
  rcases htypes v hvD j hvj with hj | hj | hj
  · exact (hvi (hj ▸ hvj)).elim
  · subst j
    obtain ⟨b, hb, hub⟩ := hq.first_minus
    have hbD : ∃ x ∈ D, G.Adj x b := ⟨u, huD, hub⟩
    exact ⟨b, Or.inl hb, hbD, hfull _ v hvD hvj b
      (Or.inr (by rw [hb]; fin_cases i <;> decide)) hbD⟩
  · subst j
    obtain ⟨b, hb, hub⟩ := hq.first_plus
    have hbD : ∃ x ∈ D, G.Adj x b := ⟨u, huD, hub⟩
    exact ⟨b, Or.inr hb, hbD, hfull _ v hvD hvj b
      (Or.inl (by rw [hb]; fin_cases i <;> decide)) hbD⟩

/-- Claim `clm:Ni-complete`: every central boundary vertex is complete to
the four near core bags. All selection of non-V components is proved here. -/
theorem central_boundary_complete (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀ z ∈ D, z ∉ H.carrier ∧ ¬H.IsCompleteVertex z) (i : Fin 7)
    (hex : ∃ v ∈ D, H.IsVVertex i v)
    (htypes : ∀ v ∈ D, ∀ j, H.IsVVertex j v → j = i ∨ j = i + 1 ∨ j = i - 1)
    (hfull : ∀ j : Fin 7, ∀ v ∈ D, H.IsVVertex j v → ∀ n : H.carrier,
      (H.bag n = j - 3 ∨ H.bag n = j + 3) → (∃ x ∈ D, G.Adj x n) → G.Adj v n)
    (hhit : H.OppositeBoundaryPathHits D i)
    (a : H.carrier) (ha : H.bag a = i) (haD : ∃ x ∈ D, G.Adj x a) :
    ∀ b : H.carrier, (H.bag b = i - 2 ∨ H.bag b = i - 1 ∨
      H.bag b = i + 1 ∨ H.bag b = i + 2) → G.Adj a b := by
  classical
  obtain ⟨x, hxD, hxa⟩ := haD
  by_cases hxV : ∃ j, H.IsVVertex j x
  · have hxi : H.IsVVertex i x := by
      by_contra hxi
      obtain ⟨b, hb, _, hxb⟩ := H.other_type_sees_opposite_boundary D i hex htypes hfull hxD hxV hxi
      apply hhit.no_type_free_region (singleton_connected x).preconnected
        (fun z hz => (show z = x from hz).symm ▸ hxD)
        (fun z hz => (show z = x from hz).symm ▸ hxi) a b ha hb
      · exact ⟨x, rfl, hxa⟩
      · exact ⟨x, rfl, hxb⟩
    have hy := hxi.isY_of_central_neighbor hG hT hmax ⟨a, ha, hxa⟩
    intro b hb
    exact hy.central_complete a b ha hxa hb
  · have hxnone : ∀ j, ¬H.IsVVertex j x := fun j hj => hxV ⟨j, hj⟩
    obtain ⟨v0, hv0D, hv0⟩ := hex
    obtain ⟨X, hX, hXV, hxX, v, hvD, hv, hvX⟩ := H.nonV_region_with_V_neighbor D hD hout
      ⟨v0, hv0D, i, hv0⟩ hxD hxnone
    have hvi : H.IsVVertex i v := by
      apply Classical.byContradiction
      intro hvi
      obtain ⟨b, hb, _, hvb⟩ := H.other_type_sees_opposite_boundary D i
        ⟨v0, hv0D, hv0⟩ htypes hfull hvD hv hvi
      have hY : (G.induce (X ∪ {v})).Connected := by
        obtain ⟨z, hz, hvz⟩ := hvX
        exact SimpleGraph.induce_connected_adj_union hX (singleton_connected v) hz rfl hvz.symm
      apply hhit.no_type_free_region hY.preconnected
        (by intro z hz; rcases hz with hz | hz; exact (hXV z hz).1; exact (show z = v from hz).symm ▸ hvD)
        (by
          intro z hz
          rcases hz with hz | hz
          · exact (hXV z hz).2.2.2 i
          · exact (show z = v from hz).symm ▸ hvi) a b ha hb
      · exact ⟨x, Or.inl hxX, hxa⟩
      · exact ⟨v, Or.inr rfl, hvb⟩
    have haX : ∃ z ∈ X, G.Adj a.val z := ⟨x, hxX, hxa.symm⟩
    obtain ⟨p, hp, hpX⟩ := induced_path_through_connected X hX.preconnected haX hvX
    exact (H.central_paths_odd_complete_of_path_lemmas hG.2 (H.noVConfinement hG hT hmax)
      (H.nonVNearPathObstruction hG hT hmax) hX (fun z hz => (hXV z hz).2) hvi hvX a ha
      ⟨x, hxX, hxa⟩ p hp hpX).2

end HeptagramBagSystem
end TwoP3
