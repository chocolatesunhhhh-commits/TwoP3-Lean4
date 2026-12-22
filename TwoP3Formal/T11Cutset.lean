import TwoP3Formal.T11Connectivity
import TwoP3Formal.Multipartite
import TwoP3Formal.CutsetParity

/-! The actual compliant cutset in the `T11` branch. -/
namespace TwoP3
open SimpleGraph
namespace T11BagSystem
variable {V : Type*} {G : SimpleGraph V}

theorem completeSet_disjoint_carrier (S : T11BagSystem G) {v : V}
    (hv : v ∈ S.completeSet) : v ∉ S.carrier := by
  intro hvW
  exact G.loopless v (hv ⟨v, hvW⟩)

/-- The universal attachment set is genuinely complete multipartite. -/
theorem completeSet_noCoP3 (S : T11BagSystem G) (hG : Admissible G) :
    NoCoP3 (G.induce S.completeSet) := by
  let e := antiC7EmbeddingT11Blowup S.bag S.surjective
  apply noCoP3_of_complete_to_core hG.1
    ((S.embedding.comp e).comp coP3EmbeddingAntiC7) S.completeSet
  intro v hv i
  exact hv (e (coP3EmbeddingAntiC7 i))

/-- A nonedge between core boundary vertices belongs to one bag. -/
theorem boundary_nonedge_same_bag (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal) (X : Set V)
    (hconn : (G.induce X).Connected)
    (hout : ∀ z ∈ X, z ∉ S.carrier ∧ z ∉ S.completeSet)
    {a b : S.carrier}
    (ha : a.val ∈ externalNeighborhood G X) (hb : b.val ∈ externalNeighborhood G X)
    (hn : ¬G.Adj a b) : S.bag a = S.bag b := by
  apply (S.connected_attachment hG hmax X hconn hout ?_ ?_).resolve_left hn
  · obtain ⟨x, hx, hax⟩ := ha.2
    exact ⟨x, hx, hax.symm⟩
  · obtain ⟨x, hx, hbx⟩ := hb.2
    exact ⟨x, hx, hbx.symm⟩

/-- The boundary of a connected external region is complete multipartite. -/
theorem external_boundary_noCoP3 (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal) (X : Set V)
    (hconn : (G.induce X).Connected)
    (hout : ∀ z ∈ X, z ∉ S.carrier ∧ z ∉ S.completeSet)
    (hboundary : externalNeighborhood G X ⊆ S.carrier ∪ S.completeSet) :
    NoCoP3 (G.induce (externalNeighborhood G X)) := by
  intro a b c hab hac hbc
  rcases hboundary c.property with hcW | hcK
  · have haW : a.val ∈ S.carrier := (hboundary a.property).resolve_right
      (fun haK => hac (haK ⟨c.val, hcW⟩))
    have hbW : b.val ∈ S.carrier := (hboundary b.property).resolve_right
      (fun hbK => hbc (hbK ⟨c.val, hcW⟩))
    have heqa := S.boundary_nonedge_same_bag hG hmax X hconn hout
      (a := ⟨a.val, haW⟩) (b := ⟨c.val, hcW⟩) a.property c.property hac
    have heqb := S.boundary_nonedge_same_bag hG hmax X hconn hout
      (a := ⟨b.val, hbW⟩) (b := ⟨c.val, hcW⟩) b.property c.property hbc
    have hh := (S.adj_iff ⟨a.val, haW⟩ ⟨b.val, hbW⟩).mp hab
    rw [heqa, heqb] at hh
    exact T11.loopless _ hh
  · have haK : a.val ∈ S.completeSet := (hboundary a.property).resolve_left
      (fun haW => hac (hcK ⟨a.val, haW⟩).symm)
    have hbK : b.val ∈ S.completeSet := (hboundary b.property).resolve_left
      (fun hbW => hbc (hcK ⟨b.val, hbW⟩).symm)
    exact S.completeSet_noCoP3 hG ⟨a.val, haK⟩ ⟨b.val, hbK⟩ ⟨c.val, hcK⟩ hab hac hbc

/-- The boundary meets at most three core bags. -/
theorem boundary_label_cover (S : T11BagSystem G) (X : Set V)
    (a : S.carrier) (ha : a.val ∈ externalNeighborhood G X) :
    S.bag a ∈ S.neighborLabels X := by
  obtain ⟨x, hx, hax⟩ := ha.2
  exact (S.mem_neighborLabels X _).mpr ⟨a, rfl, x, hx, hax.symm⟩

/-- Every boundary vertex sees the surviving connected core. -/
theorem external_boundary_sees_remainder (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal) (X : Set V)
    (hconn : (G.induce X).Connected)
    (hout : ∀ z ∈ X, z ∉ S.carrier ∧ z ∉ S.completeSet)
    (hboundary : externalNeighborhood G X ⊆ S.carrier ∪ S.completeSet) :
    ∀ u ∈ externalNeighborhood G X,
      ∃ b ∈ S.carrier \ externalNeighborhood G X, G.Adj u b := by
  have hcard := S.connected_neighborLabels_card_le_three hG hmax X hconn.preconnected hout
  intro u hu
  rcases hboundary hu with huW | huK
  · obtain ⟨b, hb, hub⟩ := S.exists_neighbor_outside_of_label_cover
      (externalNeighborhood G X) (S.neighborLabels X) hcard
      (S.boundary_label_cover X) ⟨u, huW⟩
    exact ⟨b.val, ⟨b.property, hb⟩, hub⟩
  · obtain ⟨a, _⟩ := S.surjective 0
    obtain ⟨b, hb, _⟩ := S.exists_neighbor_outside_of_label_cover
      (externalNeighborhood G X) (S.neighborLabels X) hcard (S.boundary_label_cover X) a
    exact ⟨b.val, ⟨b.property, hb⟩, huK b⟩

/-- Every nonadjacent pair in the boundary has a common neighbor outside it. -/
theorem external_boundary_common_neighbor (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal) (X : Set V)
    (hconn : (G.induce X).Connected)
    (hout : ∀ z ∈ X, z ∉ S.carrier ∧ z ∉ S.completeSet)
    (hboundary : externalNeighborhood G X ⊆ S.carrier ∪ S.completeSet)
    {u v : V} (hu : u ∈ externalNeighborhood G X) (hv : v ∈ externalNeighborhood G X)
    (hn : ¬G.Adj u v) :
    ∃ b, b ∉ externalNeighborhood G X ∧ G.Adj u b ∧ G.Adj v b := by
  have hcard := S.connected_neighborLabels_card_le_three hG hmax X hconn.preconnected hout
  rcases hboundary hu with huW | huK
  · have hvW : v ∈ S.carrier := (hboundary hv).resolve_right
      (fun hvK => hn (hvK ⟨u, huW⟩).symm)
    have heq := S.boundary_nonedge_same_bag hG hmax X hconn hout
      (a := ⟨u, huW⟩) (b := ⟨v, hvW⟩) hu hv hn
    obtain ⟨b, hb, hub, hvb⟩ := S.same_bag_common_neighbor_outside
      (externalNeighborhood G X) (S.neighborLabels X) hcard (S.boundary_label_cover X) heq
    exact ⟨b.val, hb, hub, hvb⟩
  · have hvK : v ∈ S.completeSet := (hboundary hv).resolve_left
      (fun hvW => hn (huK ⟨v, hvW⟩))
    obtain ⟨a, _⟩ := S.surjective 0
    obtain ⟨b, hb, _⟩ := S.exists_neighbor_outside_of_label_cover
      (externalNeighborhood G X) (S.neighborLabels X) hcard (S.boundary_label_cover X) a
    exact ⟨b.val, hb, huK b, hvK b⟩

private theorem closedRegion_reachable {Y X : Set V}
    (hX : ClosedConnectedRegion G Y X) {u v : (Yᶜ : Set V)}
    (hu : u.val ∈ X) (hr : (G.induce Yᶜ).Reachable u v) : v.val ∈ X := by
  obtain ⟨p⟩ := hr
  revert hu
  induction p with
  | nil => exact id
  | @cons u w v hadj p ih =>
    intro hu
    exact ih (hX.closed hu w.property hadj)

/-- The surviving core lies in a second component of the complement of the
boundary, and every boundary vertex sees both components. -/
theorem external_boundary_two_regions (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal) (X : Set V)
    (hconn : (G.induce X).Connected)
    (hout : ∀ z ∈ X, z ∉ S.carrier ∧ z ∉ S.completeSet)
    (hboundary : externalNeighborhood G X ⊆ S.carrier ∪ S.completeSet) :
    ∃ E : Set V,
      ClosedConnectedRegion G (externalNeighborhood G X) X ∧
      ClosedConnectedRegion G (externalNeighborhood G X) E ∧ Disjoint X E ∧
      (∀ u ∈ externalNeighborhood G X, ∃ v ∈ E, G.Adj u v) ∧
      S.carrier \ externalNeighborhood G X ⊆ E := by
  let Y := externalNeighborhood G X
  have hX : ClosedConnectedRegion G Y X := by
    refine ⟨?_, hconn, ?_⟩
    · intro z hz hzY
      exact hzY.1 hz
    · intro u v hu hvY huv
      by_contra hvX
      exact hvY ⟨hvX, u, hu, huv.symm⟩
  have hrem : (G.induce (S.carrier \ Y)).Connected := by
    apply S.connected_remainder_of_label_cover Y (S.neighborLabels X)
      (S.connected_neighborLabels_card_le_three hG hmax X hconn.preconnected hout)
      (S.boundary_label_cover X)
  obtain ⟨b⟩ := hrem.nonempty
  let d : OutsideComponent G Y :=
    (G.induce Yᶜ).connectedComponentMk ⟨b.val, b.property.2⟩
  let E := outsidePart G Y d
  have hE : ClosedConnectedRegion G Y E := outsidePart_closedConnectedRegion Y d
  let inclusion : G.induce (S.carrier \ Y) →g G.induce Yᶜ :=
    ⟨fun v => ⟨v.val, v.property.2⟩, fun h => h⟩
  have hcoreE : S.carrier \ Y ⊆ E := by
    intro z hz
    refine ⟨hz.2, ?_⟩
    exact SimpleGraph.ConnectedComponent.sound
      ((hrem.preconnected ⟨z, hz⟩ b).map inclusion)
  have hXE : Disjoint X E := by
    apply Set.disjoint_left.mpr
    intro z hzX hzE
    obtain ⟨hzY, hzd⟩ := hzE
    have hr : (G.induce Yᶜ).Reachable ⟨z, hzY⟩ ⟨b.val, b.property.2⟩ :=
      SimpleGraph.ConnectedComponent.exact hzd
    have hbX := closedRegion_reachable hX hzX hr
    exact (hout b.val hbX).1 b.property.1
  refine ⟨E, hX, hE, hXE, ?_, hcoreE⟩
  intro u hu
  obtain ⟨v, hv, huv⟩ := S.external_boundary_sees_remainder hG hmax X hconn hout hboundary u hu
  exact ⟨v, hcoreE hv, huv⟩

/-- An actual outside component produces the compliant cutset asserted in
Section 4; all graph and parity conditions have been proved above. -/
noncomputable def compliantSeparation_of_external_component
    (F : FinGraph) (S : T11BagSystem F.graph) (hG : Admissible F.graph)
    (hmax : S.IsMaximal) (c : OutsideComponent F.graph (S.carrier ∪ S.completeSet)) :
    CompliantSeparation F := by
  classical
  let U := S.carrier ∪ S.completeSet
  let C := outsidePart F.graph U c
  let Y := externalNeighborhood F.graph C
  have hCconn : (F.graph.induce C).Connected :=
    (outsidePart_closedConnectedRegion U c).connected
  have hout : ∀ z ∈ C, z ∉ S.carrier ∧ z ∉ S.completeSet := by
    intro z hz
    have hn := outsidePart_not_mem_core hz
    exact ⟨fun hw => hn (Or.inl hw), fun hk => hn (Or.inr hk)⟩
  have hboundary : Y ⊆ U := outsidePart_neighbors_subset_core U c
  have hregions := S.external_boundary_two_regions hG hmax C hCconn hout hboundary
  let E := Classical.choose hregions
  have hC := (Classical.choose_spec hregions).1
  have hE := (Classical.choose_spec hregions).2.1
  have hCE := (Classical.choose_spec hregions).2.2.1
  have hseenE := (Classical.choose_spec hregions).2.2.2.1
  let A := C ∪ Y
  let B := Cᶜ
  have hcover : ∀ v, v ∈ A ∨ v ∈ B := by
    intro v
    by_cases hv : v ∈ C
    · exact Or.inl (Or.inl hv)
    · exact Or.inr hv
  have hsep : SeparatedSides F.graph A B := by
    intro v w _ hvB hwB hwA hvw
    have hvC : v ∈ C := by simpa only [B, Set.mem_compl_iff, not_not] using hvB
    exact hwA (Or.inr ⟨hwB, v, hvC, hvw.symm⟩)
  have hcut : A ∩ B = Y := by
    ext v
    constructor
    · intro hv
      exact hv.1.resolve_left hv.2
    · intro hv
      exact ⟨Or.inr hv, hv.1⟩
  refine {
    leftVerts := A
    rightVerts := B
    cover := hcover
    separated := hsep
    left_exclusive_nonempty := ?_
    right_exclusive_nonempty := ?_
    chromatic_eq := ?_ }
  · obtain ⟨v, hv⟩ := outsidePart_nonempty U c
    exact ⟨v, Or.inl hv, fun h => h hv⟩
  · have hrem := S.connected_remainder_of_label_cover Y (S.neighborLabels C)
      (S.connected_neighborLabels_card_le_three hG hmax C hCconn.preconnected hout)
      (S.boundary_label_cover C)
    obtain ⟨v⟩ := hrem.nonempty
    have hvC : v.val ∉ C := fun h => (hout v.val h).1 v.property.1
    exact ⟨v.val, hvC, fun h => h.elim hvC v.property.2⟩
  · apply chromaticNumber_eq_max_of_noCoP3_two_regions hG.2 Y C E
      (S.external_boundary_noCoP3 hG hmax C hCconn hout hboundary)
      hC hE hCE ?_ hseenE ?_ hcover hsep hcut
    · intro u hu
      exact hu.2
    · intro u hu v hv _ hnonadj
      exact S.external_boundary_common_neighbor hG hmax C hCconn hout hboundary hu hv hnonadj

/-- Without a compliant cutset every vertex outside a maximal `T11` bag
system is complete to it. This is the structural conclusion of Section 4. -/
theorem covers_of_no_compliant (F : FinGraph) (S : T11BagSystem F.graph)
    (hG : Admissible F.graph) (hmax : S.IsMaximal)
    (hcut : ¬Nonempty (CompliantSeparation F)) :
    ∀ v, v ∈ S.carrier ∨ v ∈ S.completeSet := by
  intro v
  by_contra hv
  have hvU : v ∉ S.carrier ∪ S.completeSet := hv
  let c : OutsideComponent F.graph (S.carrier ∪ S.completeSet) :=
    (F.graph.induce (S.carrier ∪ S.completeSet)ᶜ).connectedComponentMk ⟨v, hvU⟩
  exact hcut ⟨S.compliantSeparation_of_external_component F hG hmax c⟩

/-- The T11 branch with maximality discharged: any induced T11 in an
admissible finite graph without a compliant cutset extends to a bag system
whose complement is complete to the core. -/
theorem exists_covering_system_of_T11 (F : FinGraph) (hG : Admissible F.graph)
    (hcut : ¬Nonempty (CompliantSeparation F)) (he : Nonempty (T11 ↪g F.graph)) :
    ∃ S : T11BagSystem F.graph, S.IsMaximal ∧
      ∀ v, v ∈ S.carrier ∨ v ∈ S.completeSet := by
  obtain ⟨e⟩ := he
  obtain ⟨S, hS⟩ := (of_embedding e).exists_maximal
  exact ⟨S, hS, S.covers_of_no_compliant F hG hS hcut⟩

end T11BagSystem
end TwoP3
