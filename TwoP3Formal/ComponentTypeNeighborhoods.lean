import TwoP3Formal.BoundarySideCompleteness
import TwoP3Formal.NoTail

/-! Global neighborhood relations inside an actual connected outside region. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

private theorem boundary_edge_of_walk {D X : Set V} {u v : V} (p : G.Walk u v) :
    u ∈ X → v ∉ X → (∀ z ∈ p.support, z ∈ D) →
      ∃ a ∈ X, ∃ b ∈ D, b ∉ X ∧ G.Adj a b := by
  induction p with
  | nil =>
    intro hu hv _
    exact (hv hu).elim
  | @cons u w v huw p ih =>
    intro hu hv hD
    by_cases hw : w ∈ X
    · apply ih hw hv
      intro z hz
      exact hD z (by simp only [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hz)
    · refine ⟨u, hu, w, ?_, hw, huw⟩
      exact hD w (by simp only [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr p.start_mem_support)

namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- A non-V vertex in a connected region containing a V-vertex belongs to an
actual connected non-V component that has a V-vertex neighbor in the region. -/
theorem nonV_region_with_V_neighbor (H : HeptagramBagSystem G)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀ z ∈ D, z ∉ H.carrier ∧ ¬H.IsCompleteVertex z)
    (hV : ∃ v ∈ D, ∃ t, H.IsVVertex t v)
    {x : V} (hx : x ∈ D) (hxV : ∀ t, ¬H.IsVVertex t x) :
    ∃ X : Set V, (G.induce X).Connected ∧
      (∀ z ∈ X, z ∈ D ∧ z ∉ H.carrier ∧ ¬H.IsCompleteVertex z ∧ ∀ t, ¬H.IsVVertex t z) ∧
      x ∈ X ∧ ∃ v ∈ D, (∃ t, H.IsVVertex t v) ∧ ∃ z ∈ X, G.Adj v z := by
  classical
  let U : Set V := {z | z ∈ D ∧ ∀ t, ¬H.IsVVertex t z}
  have hxU : x ∈ U := ⟨hx, hxV⟩
  let c : OutsideComponent G Uᶜ :=
    (G.induce (Uᶜ)ᶜ).connectedComponentMk ⟨x, by simpa using hxU⟩
  let X := outsidePart G Uᶜ c
  have hXreg : ClosedConnectedRegion G Uᶜ X := outsidePart_closedConnectedRegion Uᶜ c
  have hXU : X ⊆ U := by
    intro z hz
    simpa using hXreg.outside hz
  have hxX : x ∈ X := ⟨by simpa using hxU, rfl⟩
  refine ⟨X, hXreg.connected, ?_, hxX, ?_⟩
  · intro z hz
    have hzU := hXU hz
    exact ⟨hzU.1, (hout z hzU.1).1, (hout z hzU.1).2, hzU.2⟩
  · obtain ⟨v0, hv0D, t0, hv0⟩ := hV
    have hv0X : v0 ∉ X := fun hh => (hXU hh).2 t0 hv0
    obtain ⟨q⟩ := hD ⟨x, hx⟩ ⟨v0, hv0D⟩
    let p := q.map (SimpleGraph.Embedding.induce D).toHom
    have hsub : ∀ z ∈ p.support, z ∈ D := by
      intro z hz
      obtain ⟨k, hk, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
      have heq : (q.getVert k).val = z := by simpa only [p, walk_getVert_map] using hk
      exact heq ▸ (q.getVert k).property
    obtain ⟨a, haX, b, hbD, hbX, hab⟩ := boundary_edge_of_walk p hxX hv0X hsub
    have hbV : ∃ t, H.IsVVertex t b := by
      by_contra hn
      have hbU : b ∈ U := ⟨hbD, fun t ht => hn ⟨t, ht⟩⟩
      exact hbX (hXreg.closed haX (by simpa using hbU) hab)
    exact ⟨b, hbD, hbV, a, haX, hab.symm⟩

/-- Lemma n7.7 assembled from the exact alternatives supplied by the component
support lemmas. The output concerns the actual opposite boundary vertices. -/
theorem V_complete_opposite_boundary (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hblock : H.NonVNearPathObstruction) (D : Set V) (hD : (G.induce D).Preconnected)
    (hDW : D ⊆ H.carrierᶜ) (t : Fin 7)
    (hshape : (∃ v ∈ D, H.IsVVertex (t + 1) v ∨ H.IsVVertex (t - 1) v) ∨
      ∃ r : Fin 7, (r = t - 2 ∨ r = t + 2) ∧
        ∀ w : H.carrier, (∃ x ∈ D, G.Adj x w) → TailFourBagSupport t r (H.bag w))
    {v : V} (hv : H.IsVVertex t v) (hvD : v ∈ D)
    (w : H.carrier) (hw : H.bag w = t - 3 ∨ H.bag w = t + 3)
    (hwD : ∃ x ∈ D, G.Adj x w) : G.Adj v w := by
  rcases hshape with ⟨z, _, hz⟩ | ⟨r, hr, hconf⟩
  · exact hv.complete_opposites_of_consecutive_type hz hG hT hmax
      (H.noVConfinement hG hT hmax) hblock w hw
  · exact H.complete_opposite_boundary_of_four_bag_support hG.2 D hD hDW t r hr hconf hv hvD w hw hwD

/-- The common-neighborhood conclusion of n7.7. -/
theorem V_opposite_neighborhood_eq (H : HeptagramBagSystem G)
    (D : Set V) (t : Fin 7)
    (hfull : ∀ v ∈ D, H.IsVVertex t v → ∀ w : H.carrier,
      (H.bag w = t - 3 ∨ H.bag w = t + 3) → (∃ x ∈ D, G.Adj x w) → G.Adj v w)
    {u v : V} (huD : u ∈ D) (hvD : v ∈ D) (hu : H.IsVVertex t u) (hv : H.IsVVertex t v)
    (w : H.carrier) (hw : H.bag w = t - 3 ∨ H.bag w = t + 3) :
    G.Adj u w ↔ G.Adj v w :=
  ⟨fun huw => hfull v hvD hv w hw ⟨u, huD, huw⟩,
   fun hvw => hfull u huD hu w hw ⟨v, hvD, hvw⟩⟩

/-- Global Lemma n7.8. Component selection is proved using connectedness;
only the preceding n7.7 boundary completeness conclusion is an input. -/
theorem one_type_side_boundary_complete (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (hblock : H.NonVNearPathObstruction) (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀ z ∈ D, z ∉ H.carrier ∧ ¬H.IsCompleteVertex z) (t : Fin 7)
    (hexV : ∃ v ∈ D, H.IsVVertex t v)
    (htypes : ∀ v ∈ D, ∀ j, H.IsVVertex j v → j = t)
    (hfull : ∀ v ∈ D, H.IsVVertex t v → ∀ n : H.carrier,
      (H.bag n = t - 3 ∨ H.bag n = t + 3) → (∃ x ∈ D, G.Adj x n) → G.Adj v n)
    (w n : H.carrier) (hw : H.bag w = t - 2 ∨ H.bag w = t + 2)
    (hn : H.bag n = t - 3 ∨ H.bag n = t + 3)
    (hwD : ∃ x ∈ D, G.Adj x w) (hnD : ∃ x ∈ D, G.Adj x n) : G.Adj w n := by
  classical
  obtain ⟨x, hxD, hxw⟩ := hwD
  by_cases hxV : ∃ j, H.IsVVertex j x
  · obtain ⟨j, hxj⟩ := hxV
    have hxt : H.IsVVertex t x := htypes x hxD j hxj ▸ hxj
    exact hxt.two_step_neighbor_complete hG hT hmax w n hw hn hxw (hfull x hxD hxt n hn hnD)
  · have hxnone : ∀ j, ¬H.IsVVertex j x := fun j hj => hxV ⟨j, hj⟩
    obtain ⟨v0, hv0D, hv0⟩ := hexV
    obtain ⟨X, hX, hXV, hxX, v, hvD, ⟨j, hvj⟩, hvX⟩ :=
      H.nonV_region_with_V_neighbor D hD hout ⟨v0, hv0D, t, hv0⟩ hxD hxnone
    have hvt : H.IsVVertex t v := htypes v hvD j hvj ▸ hvj
    exact hvt.two_step_boundary_complete_via_nonV_region hG hT hmax
      (H.noVConfinement hG hT hmax) hblock hX (fun z hz => (hXV z hz).2) hvX w n hw hn
      ⟨x, hxX, hxw⟩ (hfull v hvD hvt n hn hnD)

end HeptagramBagSystem
end TwoP3
