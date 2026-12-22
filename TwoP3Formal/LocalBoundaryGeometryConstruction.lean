import TwoP3Formal.LocalBoundaryGeometry
import TwoP3Formal.ComponentNormalization

/-! Discharging all local coloring geometry from the graph hypotheses. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

private theorem active_near : ∀ (two : Bool) (t j : Fin 7),
    LocalActiveType two t → LocalActiveType two j → j = t ∨ j = t + 1 ∨ j = t - 1 := by
  unfold LocalActiveType
  decide +kernel

private theorem single_four_support : ∀ i : Fin 7,
    NormalizedBoundarySupport false i → TailFourBagSupport 4 2 i := by
  unfold NormalizedBoundarySupport LocalActiveType TailFourBagSupport
  decide

private theorem opposite_boundary_pair_complete {D : Set V} {t : Fin 7}
    (ht : H.OccursIn D t)
    (hfull : ∀ v ∈ D, H.IsVVertex t v → ∀ w : H.carrier,
      (H.bag w = t - 3 ∨ H.bag w = t + 3) → (∃ x ∈ D, G.Adj x w) → G.Adj v w)
    (a b : H.carrier) (ha : H.bag a = t - 3) (hb : H.bag b = t + 3)
    (haD : ∃ x ∈ D, G.Adj x a) (hbD : ∃ x ∈ D, G.Adj x b) : G.Adj a b := by
  obtain ⟨v, hvD, hv⟩ := ht
  have hva := hfull v hvD hv a (Or.inl ha) haD
  have hvb := hfull v hvD hv b (Or.inr hb) hbD
  obtain ⟨z, p, hp⟩ := hv
  exact hp.opposite_complete a b ha hva hb hvb

/-- Every field of the local geometry is a consequence of the original
forbidden-subgraph assumptions and the actual normalized component shape. -/
theorem localBoundaryGeometry_of_shape
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V)
    (hD : ClosedConnectedRegion G (H.carrier ∪ {x | H.IsCompleteVertex x}) D)
    (two : Bool) (hocc : ∀ t, LocalActiveType two t ↔ H.OccursIn D t)
    (hsupp : ∀ w : H.carrier, (∃ x ∈ D, G.Adj x w) →
      NormalizedBoundarySupport two (H.bag w)) : H.LocalBoundaryGeometry D two := by
  have hout : ∀ x ∈ D, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x := by
    intro x hx
    exact ⟨fun hh => hD.outside hx (Or.inl hh), fun hh => hD.outside hx (Or.inr hh)⟩
  have hDW : D ⊆ H.carrierᶜ := fun x hx => (hout x hx).1
  have h4 : LocalActiveType two 4 := Or.inl rfl
  have hex4 : H.OccursIn D 4 := (hocc 4).mp h4
  have htypes : ∀ v ∈ D, ∀ t, H.IsVVertex t v → LocalActiveType two t :=
    fun v hv t hvt => (hocc t).mpr ⟨v, hv, hvt⟩
  have hfull : ∀ t, LocalActiveType two t → ∀ v ∈ D, H.IsVVertex t v →
      ∀ w : H.carrier, (H.bag w = t - 3 ∨ H.bag w = t + 3) →
        (∃ x ∈ D, G.Adj x w) → G.Adj v w := by
    intro t ht v hvD hv w hw hwD
    apply H.V_complete_opposite_boundary hG hT hmax (H.nonVNearPathObstruction hG hT hmax)
      D hD.connected.preconnected hDW t ?_ hv hvD w hw hwD
    rcases ht with rfl | ⟨htwo, rfl⟩
    · by_cases htwo : two = true
      · obtain ⟨z, hzD, hz⟩ := (hocc 5).mp (Or.inr ⟨htwo, rfl⟩)
        exact Or.inl ⟨z, hzD, Or.inl hz⟩
      · have hf : two = false := by cases two <;> simp_all
        exact Or.inr ⟨2, Or.inl (by decide), fun w hw =>
          single_four_support (H.bag w) (by simpa only [hf] using hsupp w hw)⟩
    · obtain ⟨z, hzD, hz⟩ := hex4
      exact Or.inl ⟨z, hzD, Or.inr hz⟩
  have hhit : ∀ t, LocalActiveType two t → H.OppositeBoundaryPathHits D t := by
    intro t ht a b ha _ hb _ p hp hpD
    exact (H.component_central_opposite_paths hG hT hmax D hD.connected.preconnected
      hout ((hocc t).mp ht) a b ha hb p hp hpD).2
  have hcentral : ∀ t, LocalActiveType two t →
      ∃ z : H.carrier, H.bag z = t ∧ ∃ x ∈ D, G.Adj x z := by
    intro t ht
    obtain ⟨v, hvD, hv⟩ := (hocc t).mp ht
    exact (H.mem_neighborIndices D t).mp (hv.central_bag_occupied_in_region hD hvD)
  have hNi : ∀ t, LocalActiveType two t → ∀ z : H.carrier, H.bag z = t →
      (∃ x ∈ D, G.Adj x z) → ∀ w : H.carrier,
        (H.bag w = t - 2 ∨ H.bag w = t - 1 ∨ H.bag w = t + 1 ∨ H.bag w = t + 2) →
        G.Adj z w := by
    intro t ht z hz hzD
    exact H.central_boundary_complete hG hT hmax D hD.connected.preconnected hout t
      ((hocc t).mp ht) (fun v hv j hvj => active_near two t j ht (htypes v hv j hvj))
      (fun j v hv hvj => hfull j (htypes v hv j hvj) v hv hvj) (hhit t ht) z hz hzD
  refine ⟨hocc, hsupp, hcentral, hfull, hNi, hhit, ?_⟩
  have h01 : ∀ a b : H.carrier, H.bag a = 0 → H.bag b = 1 →
      (∃ x ∈ D, G.Adj x a) → (∃ x ∈ D, G.Adj x b) → G.Adj a b := by
    intro a b ha hb haD hbD
    exact (opposite_boundary_pair_complete hex4 (hfull 4 h4) b a hb ha hbD haD).symm
  have h12_02 : ∀ r : Fin 7, (r = 0 ∨ r = 1) →
      ∀ a b : H.carrier, H.bag a = r → H.bag b = 2 →
        (∃ x ∈ D, G.Adj x a) → (∃ x ∈ D, G.Adj x b) → G.Adj a b := by
    by_cases htwo : two = true
    · have h5 : LocalActiveType two 5 := Or.inr ⟨htwo, rfl⟩
      have hex5 : H.OccursIn D 5 := (hocc 5).mp h5
      have h12 : ∀ a b : H.carrier, H.bag a = 1 → H.bag b = 2 →
          (∃ x ∈ D, G.Adj x a) → (∃ x ∈ D, G.Adj x b) → G.Adj a b := by
        intro a b ha hb haD hbD
        exact (opposite_boundary_pair_complete hex5 (hfull 5 h5) b a hb ha hbD haD).symm
      intro r hr a b ha hb haD hbD
      rcases hr with rfl | rfl
      · obtain ⟨v, hvD, z, p, hp⟩ := hex4
        obtain ⟨m, hm, hvm⟩ := hp.first_minus
        have hmD : ∃ x ∈ D, G.Adj x m := ⟨v, hvD, hvm⟩
        exact H.axioms.close_triangle 0 a m b ha hm hb
          (h01 a m ha hm haD hmD) (h12 m b hm hb hmD hbD)
      · exact h12 a b ha hb haD hbD
    · have hf : two = false := by cases two <;> simp_all
      have hone : ∀ v ∈ D, ∀ j, H.IsVVertex j v → j = 4 := by
        intro v hv j hvj
        have hh := htypes v hv j hvj
        simpa only [LocalActiveType, hf, Bool.false_eq_true, false_and, or_false] using hh
      intro r hr a b ha hb haD hbD
      apply (H.one_type_side_boundary_complete hG hT hmax (H.nonVNearPathObstruction hG hT hmax)
        D hD.connected.preconnected hout 4 hex4 hone (hfull 4 h4) b a
        (Or.inl hb) ?_ hbD haD).symm
      rcases hr with rfl | rfl
      · exact Or.inr ha
      · exact Or.inl ha
  intro i j hij u v hu hv
  obtain ⟨huW, huN, hui⟩ := hu
  obtain ⟨hvW, hvN, hvj⟩ := hv
  let u' : H.carrier := ⟨u, huW⟩
  let v' : H.carrier := ⟨v, hvW⟩
  have huD : ∃ x ∈ D, G.Adj x u' := H.boundaryCorePart_neighbor ⟨huW, huN, hui⟩
  have hvD : ∃ x ∈ D, G.Adj x v' := H.boundaryCorePart_neighbor ⟨hvW, hvN, hvj⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact h01 u' v' hui hvj huD hvD
    | exact (h01 v' u' hvj hui hvD huD).symm
    | exact h12_02 0 (Or.inl rfl) u' v' hui hvj huD hvD
    | exact h12_02 1 (Or.inr rfl) u' v' hui hvj huD hvD
    | exact (h12_02 0 (Or.inl rfl) v' u' hvj hui hvD huD).symm
    | exact (h12_02 1 (Or.inr rfl) v' u' hvj hui hvD huD).symm

theorem NormalizedComponentShape.localGeometry
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {D : Set V} (hD : ClosedConnectedRegion G (H.carrier ∪ {x | H.IsCompleteVertex x}) D)
    (hshape : H.NormalizedComponentShape D) : ∃ two, H.LocalBoundaryGeometry D two := by
  obtain ⟨two, hocc, hsupp⟩ := hshape.local_shape
  exact ⟨two, localBoundaryGeometry_of_shape hG hT hmax D hD two hocc hsupp⟩

end HeptagramBagSystem
end TwoP3
