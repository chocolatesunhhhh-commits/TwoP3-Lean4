import TwoP3Formal.HeptagramComponentParity
import TwoP3Formal.HeptagramConnectivity

/-!
# The boundary of a confined non-V component

The core-neighborhood fibers and the stable multipartite classes in `K`
form a semi-harmonious partition of the external neighborhood. Empty fibers
are removed. The proof constructs the second boundary-complete component
from the four core bags outside the three-bag neighborhood.
-/

namespace TwoP3
open SimpleGraph

variable {V I J : Type*} {G : SimpleGraph V} {X : I → Set V}

theorem SemiHarmoniousPartition.reindex (hX : SemiHarmoniousPartition G X) (e : J ≃ I) :
    SemiHarmoniousPartition G (fun j => X (e j)) := by
  have hunion : (⋃ j, X (e j)) = ⋃ i, X i := by
    ext v
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨e j, hj⟩
    · rintro ⟨i, hi⟩
      exact ⟨e.symm i, by simpa using hi⟩
  refine ⟨fun j => hX.nonempty (e j), ?_, ?_, ?_⟩
  · intro i j hij
    exact hX.disjoint (fun heq => hij (e.injective heq))
  · intro i j u v hu hv p hp hout
    have hout' : InteriorOutside p (⋃ i, X i) := hunion ▸ hout
    exact (hX.parity (e i) (e j) hu hv p hp hout').trans
      ⟨fun heq => e.injective heq, congrArg e⟩
  · rcases hX.almost_complete with hc | ⟨a, b, hab, hc⟩
    · left
      intro i j hij u v hu hv
      exact hc (fun heq => hij (e.injective heq)) hu hv
    · right
      refine ⟨e.symm a, e.symm b, fun heq => hab (e.symm.injective heq), ?_⟩
      intro i j hij hex u v hu hv
      have tr (k : J) (z : I) (hz : k ≠ e.symm z) : e k ≠ z := by
        intro heq
        exact hz (by simpa using congrArg e.symm heq)
      apply hc (fun heq => hij (e.injective heq)) ?_ hu hv
      exact hex.elim (fun h => Or.inl ⟨tr i a h.1, tr i b h.2⟩)
        (fun h => Or.inr ⟨tr j a h.1, tr j b h.2⟩)

abbrev NonemptyPartIndex (X : I → Set V) := {i : I // (X i).Nonempty}

def nonemptyParts (X : I → Set V) : NonemptyPartIndex X → Set V := fun i => X i.val

theorem nonemptyParts_union (X : I → Set V) : (⋃ i, nonemptyParts X i) = ⋃ i, X i := by
  ext v
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i.val, hi⟩
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨⟨i, v, hi⟩, hi⟩

private theorem complete_nonemptyParts_of_missing_exception {a b : I}
    (hc : CompleteExceptPair G X a b) (ha : ¬(X a).Nonempty) :
    CompleteParts G (nonemptyParts X) := by
  intro i j hij u v hu hv
  have hne : i.val ≠ j.val := fun heq => hij (Subtype.ext heq)
  have hia : i.val ≠ a := fun heq => ha (heq ▸ i.property)
  have hja : j.val ≠ a := fun heq => ha (heq ▸ j.property)
  apply hc hne ?_ hu hv
  by_cases hib : i.val = b
  · exact Or.inr ⟨hja, fun hjb => hne (hib.trans hjb.symm)⟩
  · exact Or.inl ⟨hia, hib⟩

theorem almost_complete_nonemptyParts
    (h : CompleteParts G X ∨ ∃ a b, a ≠ b ∧ CompleteExceptPair G X a b) :
    CompleteParts G (nonemptyParts X) ∨ ∃ a b, a ≠ b ∧
      CompleteExceptPair G (nonemptyParts X) a b := by
  classical
  rcases h with hc | ⟨a, b, hab, hc⟩
  · exact Or.inl (fun {_ _} hij {_ _} hu hv => hc (fun heq => hij (Subtype.ext heq)) hu hv)
  · by_cases ha : (X a).Nonempty
    · by_cases hb : (X b).Nonempty
      · right
        refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun heq => hab (congrArg Subtype.val heq), ?_⟩
        intro i j hij hex u v hu hv
        have tr (k : NonemptyPartIndex X) (z : I) (hz : (X z).Nonempty)
            (hneq : k ≠ ⟨z, hz⟩) : k.val ≠ z := fun heq => hneq (Subtype.ext heq)
        apply hc (fun heq => hij (Subtype.ext heq)) ?_ hu hv
        exact hex.elim (fun h => Or.inl ⟨tr i a ha h.1, tr i b hb h.2⟩)
          (fun h => Or.inr ⟨tr j a ha h.1, tr j b hb h.2⟩)
      · left
        apply complete_nonemptyParts_of_missing_exception (a := b) (b := a) ?_ hb
        intro i j hij hex u v hu hv
        exact hc hij (hex.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)) hu hv
    · exact Or.inl (complete_nonemptyParts_of_missing_exception hc ha)

/-- A connected set outside a boundary lies in one actual outside component. -/
theorem connected_set_in_outside_component (Y R : Set V) (hR : (G.induce R).Connected)
    (hRY : R ⊆ Yᶜ) : ∃ c : OutsideComponent G Y, R ⊆ outsidePart G Y c := by
  let f : G.induce R →g G.induce Yᶜ :=
    ⟨fun v => ⟨v.val, hRY v.property⟩, fun h => h⟩
  obtain ⟨r⟩ := hR.nonempty
  refine ⟨(G.induce Yᶜ).connectedComponentMk (f r), ?_⟩
  intro v hv
  refine ⟨hRY hv, ?_⟩
  exact (SimpleGraph.ConnectedComponent.sound ((hR r ⟨v, hv⟩).map f)).symm

/-- Closed connected regions that are joined by a path outside the boundary
must coincide there. In particular, a vertex outside one region certifies
that a second connected region is disjoint from it. -/
theorem ClosedConnectedRegion.disjoint_of_vertex {Y D E : Set V}
    (hD : ClosedConnectedRegion G Y D) (hE : ClosedConnectedRegion G Y E)
    (hex : ∃ r ∈ E, r ∉ D) : Disjoint D E := by
  obtain ⟨r, hrE, hrD⟩ := hex
  apply Set.disjoint_left.mpr
  intro v hvD hvE
  obtain ⟨p⟩ := hE.connected ⟨v, hvE⟩ ⟨r, hrE⟩
  have propagate : ∀ {x y : E}, (G.induce E).Walk x y → x.val ∈ D → y.val ∈ D := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons x y z hxy q ih => exact fun hx => ih (hD.closed hx (hE.outside y.property) hxy)
  exact hrD (propagate p hvD)

private theorem outside_three_consecutive :
    ∀ t i : Fin 7, ¬ThreeConsecutive t i ↔
      i = t + 2 ∨ i = (t + 2) + 1 ∨ i = (t + 2) + 2 ∨ i = (t + 2) + 3 := by
  decide +kernel

private theorem three_consecutive_sees_complement :
    ∀ t i : Fin 7, ThreeConsecutive t i →
      ∃ j, ¬ThreeConsecutive t j ∧
        (j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2) := by
  decide +kernel

private theorem three_consecutive_regular_pair :
    ∀ t i j : Fin 7, ThreeConsecutive t i → ThreeConsecutive t j → i ≠ j →
      ((i ≠ t - 1 ∧ i ≠ t + 1) ∨ (j ≠ t - 1 ∧ j ≠ t + 1)) →
      j = i + 1 ∨ i = j + 1 := by
  decide +kernel

theorem externalNeighborhood_closedConnectedRegion (D : Set V)
    (hD : (G.induce D).Connected) :
    ClosedConnectedRegion G (externalNeighborhood G D) D := by
  refine ⟨?_, hD, ?_⟩
  · intro v hvD hvY
    exact hvY.1 hvD
  · intro u v hu hv hadj
    by_contra hvD
    exact hv ⟨hvD, u, hu, hadj.symm⟩

/-- The four core bags missed by a confined component lie in a second
component of the complement of its boundary, and see every boundary vertex. -/
theorem FullHeptagram.confined_boundary_two_regions
    {W K D : Set V} {b : W → Fin 7}
    (h : FullHeptagram (G.induce W) b) (hDW : D ⊆ Wᶜ)
    (hD : (G.induce D).Connected)
    (hN : externalNeighborhood G D ⊆ W ∪ K)
    (hK : ∀ k ∈ K, ∀ w ∈ W, G.Adj k w) (t : Fin 7)
    (hconf : ∀ w : W, (∃ x ∈ D, G.Adj w.val x) → ThreeConsecutive t (b w)) :
    ∃ E, ClosedConnectedRegion G (externalNeighborhood G D) E ∧ Disjoint D E ∧
      (∀ u, u ∈ externalNeighborhood G D → ∃ v ∈ E, G.Adj u v) := by
  let T : Set W := {w | ¬ThreeConsecutive t (b w)}
  let R : Set V := {v | ∃ hv : v ∈ W, ¬ThreeConsecutive t (b ⟨v, hv⟩)}
  have hT : ((G.induce W).induce T).Connected := by
    have heq : T = {w | b w = t + 2 ∨ b w = (t + 2) + 1 ∨
        b w = (t + 2) + 2 ∨ b w = (t + 2) + 3} := by
      ext w
      exact outside_three_consecutive t (b w)
    rw [heq]
    exact h.four_consecutive_connected (t + 2)
  have hR : (G.induce R).Connected := by
    let f : (G.induce W).induce T →g G.induce R :=
      ⟨fun w => ⟨w.val.val, w.val.property, w.property⟩, fun hh => hh⟩
    have hf : Function.Surjective f := by
      intro v
      obtain ⟨hv, hi⟩ := v.property
      exact ⟨⟨⟨v.val, hv⟩, hi⟩, Subtype.ext rfl⟩
    exact SimpleGraph.Connected.map f hf hT
  have hRY : R ⊆ (externalNeighborhood G D)ᶜ := by
    intro v hv hvY
    obtain ⟨hvW, hi⟩ := hv
    exact hi (hconf ⟨v, hvW⟩ hvY.2)
  obtain ⟨c, hRE⟩ := connected_set_in_outside_component (externalNeighborhood G D) R hR hRY
  let E := outsidePart G (externalNeighborhood G D) c
  have hE : ClosedConnectedRegion G (externalNeighborhood G D) E :=
    outsidePart_closedConnectedRegion _ c
  obtain ⟨r⟩ := hR.nonempty
  have hrW : r.val ∈ W := r.property.choose
  have hrD : r.val ∉ D := fun hr => hDW hr hrW
  refine ⟨E, hE, (externalNeighborhood_closedConnectedRegion D hD).disjoint_of_vertex hE
    ⟨r.val, hRE r.property, hrD⟩, ?_⟩
  intro u huY
  rcases hN huY with huW | huK
  · let u' : W := ⟨u, huW⟩
    obtain ⟨j, hj, hnear⟩ := three_consecutive_sees_complement t (b u') (hconf u' huY.2)
    obtain ⟨v, hv, huv⟩ := (h.linked_of_near (b u') j hnear).1 u' rfl
    exact ⟨v.val, hRE ⟨v.property, by rwa [hv]⟩, huv⟩
  · exact ⟨r.val, hRE r.property, hK u huK r.val hrW⟩

/-- The part of one core bag on the external boundary of `D`. -/
def boundaryCorePart {W : Set V} (b : W → Fin 7) (D : Set V) (i : Fin 7) : Set V :=
  {v | ∃ hv : v ∈ W, v ∈ externalNeighborhood G D ∧ b ⟨v, hv⟩ = i}

/-- A confined component whose boundary lies in the heptagram and its
complete multipartite neighbor set has a genuine semi-harmonious boundary.
This includes empty core fibers and either exceptional fiber being empty. -/
theorem FullHeptagram.confined_boundary_semiHarmonious [Finite V]
    {W K D : Set V} {b : W → Fin 7}
    (h : FullHeptagram (G.induce W) b) (hG : OddHoleFree G)
    (hDW : D ⊆ Wᶜ) (hD : (G.induce D).Connected)
    (hN : externalNeighborhood G D ⊆ W ∪ K)
    (hK : ∀ k ∈ K, ∀ w ∈ W, G.Adj k w) (hKM : NoCoP3 (G.induce K))
    (t : Fin 7)
    (hconf : ∀ w : W, (∃ x ∈ D, G.Adj w.val x) → ThreeConsecutive t (b w)) :
    ∃ (m : ℕ) (X : Fin m → Set V), (⋃ i, X i) = externalNeighborhood G D ∧
      SemiHarmoniousPartition G X := by
  classical
  let Y := externalNeighborhood G D
  let L := Y ∩ K
  have hLM : NoCoP3 (G.induce L) := by
    intro a c d hac had hcd
    exact hKM ⟨a.val, a.property.2⟩ ⟨c.val, c.property.2⟩ ⟨d.val, d.property.2⟩
      hac had hcd
  let P := multipartite_of_noCoP3 (G.induce L) hLM
  let F : Fin P.parts ⊕ Fin 7 → Set V :=
    Sum.elim P.ambientParts (boundaryCorePart (G := G) b D)
  have hKW : Disjoint K W := Set.disjoint_left.mpr
    (fun v hvK hvW => (hK v hvK v hvW).ne rfl)
  have hFY : (⋃ i, F i) = Y := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
      cases i with
      | inl i => exact hi.choose.1
      | inr i => exact hi.choose_spec.1
    · intro hv
      rcases hN hv with hvW | hvK
      · exact Set.mem_iUnion.mpr ⟨Sum.inr (b ⟨v, hvW⟩), hvW, hv, rfl⟩
      · exact Set.mem_iUnion.mpr ⟨Sum.inl (P.bag ⟨v, hv, hvK⟩), ⟨hv, hvK⟩, rfl⟩
  have hFdisj : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro v hi hj
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        obtain ⟨hiL, hvi⟩ := hi
        obtain ⟨hjL, hvj⟩ := hj
        exact hij (congrArg Sum.inl (hvi.symm.trans hvj))
      | inr j => exact Set.disjoint_left.mp hKW hi.choose.2 hj.choose
    | inr i =>
      cases j with
      | inl j => exact Set.disjoint_left.mp hKW hj.choose.2 hi.choose
      | inr j =>
        obtain ⟨hiW, _, hvi⟩ := hi
        obtain ⟨hjW, _, hvj⟩ := hj
        exact hij (congrArg Sum.inr (hvi.symm.trans hvj))
  have hFstable : ∀ i, ∀ ⦃u v : V⦄, u ∈ F i → v ∈ F i → ¬G.Adj u v := by
    intro i u v hu hv
    cases i with
    | inl i => exact P.ambientParts_stable i hu hv
    | inr i =>
      obtain ⟨huW, _, hui⟩ := hu
      obtain ⟨hvW, _, hvi⟩ := hv
      exact h.same_bag_nonadjacent ⟨u, huW⟩ ⟨v, hvW⟩ (hui.trans hvi.symm)
  have hFcomplete : CompleteParts G F ∨ ∃ a b, a ≠ b ∧ CompleteExceptPair G F a b := by
    right
    refine ⟨Sum.inr (t - 1), Sum.inr (t + 1), ?_, ?_⟩
    · have ht : t - 1 ≠ t + 1 := by fin_cases t <;> decide
      exact fun heq => ht (Sum.inr.inj heq)
    · intro i j hij hex u v hu hv
      cases i with
      | inl i =>
        cases j with
        | inl j => exact P.ambientParts_complete (fun heq => hij (congrArg Sum.inl heq)) hu hv
        | inr j => exact hK u hu.choose.2 v hv.choose
      | inr i =>
        cases j with
        | inl j => exact (hK v hv.choose.2 u hu.choose).symm
        | inr j =>
          obtain ⟨huW, huY, hui⟩ := hu
          obtain ⟨hvW, hvY, hvj⟩ := hv
          have hti : ThreeConsecutive t i := by simpa only [hui] using hconf ⟨u, huW⟩ huY.2
          have htj : ThreeConsecutive t j := by simpa only [hvj] using hconf ⟨v, hvW⟩ hvY.2
          simp only [ne_eq, Sum.inr.injEq] at hij hex
          rcases three_consecutive_regular_pair t i j hti htj hij hex with h1 | h1
          · exact h.component_consecutive_neighbors_complete hG hDW hD.preconnected t hconf
              ⟨u, huW⟩ ⟨v, hvW⟩ huY.2 hvY.2 (by simpa only [hui, hvj] using h1)
          · exact (h.component_consecutive_neighbors_complete hG hDW hD.preconnected t hconf
              ⟨v, hvW⟩ ⟨u, huW⟩ hvY.2 huY.2 (by simpa only [hui, hvj] using h1)).symm
  have hFpar : ∀ i j, ∀ ⦃u v : V⦄, u ∈ F i → v ∈ F j → u ≠ v → ¬G.Adj u v →
      ∃ p : G.Walk u v, InducedWalk p ∧ InteriorOutside p Y ∧ (Even p.length ↔ i = j) := by
    intro i j u v hu hv _ hnadj
    have huY : u ∈ Y := hFY ▸ Set.mem_iUnion.mpr ⟨i, hu⟩
    have hvY : v ∈ Y := hFY ▸ Set.mem_iUnion.mpr ⟨j, hv⟩
    obtain ⟨p, hp, hpD⟩ := induced_path_through_connected D hD.preconnected huY.2 hvY.2
    have hpY : InteriorOutside p Y := by
      intro n hn0 hnl hnY
      exact hnY.1 (hpD n hn0 hnl)
    refine ⟨p, hp, hpY, ?_⟩
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hij : i = j := by
          by_contra hij
          exact hnadj (P.ambientParts_complete hij hu hv)
        obtain ⟨w, hw⟩ := h.bag_surjective (t + 3)
        have hmiss : ¬ThreeConsecutive t (b w) := by rw [hw]; fin_cases t <;> decide
        have huw : G.Adj u w.val := hK u hu.choose.2 w.val w.property
        have hvw : G.Adj v w.val := hK v hv.choose.2 w.val w.property
        have heven : Even p.length := hG.even_of_external_common_neighbor p hp hnadj w.val
          (not_mem_support_of_interior_in hDW p hpD w.property huw.ne.symm hvw.ne.symm)
          huw.symm hvw.symm (fun n hn0 hnl hn => hmiss (hconf w ⟨p.getVert n, hpD n hn0 hnl, hn⟩))
        exact ⟨fun _ => congrArg Sum.inl hij, fun _ => heven⟩
      | inr j => exact False.elim (hnadj (hK u hu.choose.2 v hv.choose))
    | inr i =>
      cases j with
      | inl j => exact False.elim (hnadj (hK v hv.choose.2 u hu.choose).symm)
      | inr j =>
        obtain ⟨huW, _, hui⟩ := hu
        obtain ⟨hvW, _, hvj⟩ := hv
        have hh := h.component_core_paths_parity hG hDW hD.preconnected t hconf
          ⟨u, huW⟩ ⟨v, hvW⟩ huY.2 hvY.2 p hp hpD
        simpa only [hui, hvj, Sum.inr.injEq] using hh
  let Q := nonemptyParts F
  have hQY : (⋃ i, Q i) = Y := (nonemptyParts_union F).trans hFY
  obtain ⟨E, hE, hDE, hseenE⟩ := h.confined_boundary_two_regions hDW hD hN hK t hconf
  have hQ : SemiHarmoniousPartition G Q := by
    apply semiHarmonious_of_two_regions hG Q (fun i => i.property)
      (fun i j hij => hFdisj (fun heq => hij (Subtype.ext heq)))
      (fun i => hFstable i.val) (almost_complete_nonemptyParts hFcomplete) D E
      (by rw [hQY]; exact externalNeighborhood_closedConnectedRegion D hD)
      (by rwa [hQY]) hDE
      (fun u hu => (hQY ▸ hu).2) (by rwa [hQY])
    intro i j u v hu hv hne hnadj
    obtain ⟨p, hp, hpY, hpar⟩ := hFpar i.val j.val hu hv hne hnadj
    refine ⟨p, hp, by rwa [hQY], hpar.trans ?_⟩
    exact ⟨fun heq => Subtype.ext heq, fun heq => congrArg Subtype.val heq⟩
  letI : Fintype (NonemptyPartIndex F) := Fintype.ofFinite _
  let e := (Fintype.equivFin (NonemptyPartIndex F)).symm
  refine ⟨Fintype.card (NonemptyPartIndex F), fun i => Q (e i), ?_, hQ.reindex e⟩
  change (⋃ i, Q (e i)) = Y
  rw [← hQY]
  ext v
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩,
    fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩

/-- The actual cutset conclusion of Lemma n7.3: the two proper sides are
`D ∪ N(D)` and the complement of `D`, and their chromatic maximum is the
chromatic number of the whole graph. -/
noncomputable def FullHeptagram.compliantSeparation_of_confined_component
    (F : FinGraph) {W K D : Set (Fin F.order)} {b : W → Fin 7}
    (h : FullHeptagram (F.graph.induce W) b) (hG : OddHoleFree F.graph)
    (hDW : D ⊆ Wᶜ) (hD : (F.graph.induce D).Connected)
    (hN : externalNeighborhood F.graph D ⊆ W ∪ K)
    (hK : ∀ k ∈ K, ∀ w ∈ W, F.graph.Adj k w) (hKM : NoCoP3 (F.graph.induce K))
    (t : Fin 7)
    (hconf : ∀ w : W, (∃ x ∈ D, F.graph.Adj w.val x) → ThreeConsecutive t (b w)) :
    CompliantSeparation F := by
  classical
  apply Classical.choice
  let Y := externalNeighborhood F.graph D
  let A := D ∪ Y
  let B := Dᶜ
  obtain ⟨m, X, hXY, hX⟩ := h.confined_boundary_semiHarmonious hG hDW hD hN hK hKM t hconf
  have hcover : ∀ v, v ∈ A ∨ v ∈ B := by
    intro v
    by_cases hv : v ∈ D
    · exact Or.inl (Or.inl hv)
    · exact Or.inr hv
  have hsep : SeparatedSides F.graph A B := by
    intro v w _ hvB hwB hwA hvw
    have hvD : v ∈ D := by simpa only [Set.mem_compl_iff, not_not, B] using hvB
    exact hwA (Or.inr ⟨hwB, v, hvD, hvw.symm⟩)
  have hcut : A ∩ B = ⋃ i, X i := by
    rw [hXY]
    ext v
    constructor
    · intro hv
      exact hv.1.resolve_left hv.2
    · intro hv
      exact ⟨Or.inr hv, hv.1⟩
  refine ⟨CompliantSeparation.ofSemiHarmonious hX A B hcover hsep hcut ?_ ?_⟩
  · obtain ⟨v⟩ := hD.nonempty
    exact ⟨v.val, Or.inl v.property, fun hh => hh v.property⟩
  · obtain ⟨E, hE, hDE, _⟩ := h.confined_boundary_two_regions hDW hD hN hK t hconf
    obtain ⟨v⟩ := hE.connected.nonempty
    have hvD : v.val ∉ D := fun hh => Set.disjoint_left.mp hDE hh v.property
    have hvY : v.val ∉ Y := hE.outside v.property
    exact ⟨v.val, hvD, fun hh => hh.elim hvD hvY⟩

/-- The multipartite hypothesis on `K` follows directly from the forbidden
join and the heptagram's induced co-P3. -/
theorem FullHeptagram.noCoP3_complete_neighbor_set
    {W K : Set V} {b : W → Fin 7} (h : FullHeptagram (G.induce W) b)
    (hfree : ¬Nonempty (forbidden ↪g G))
    (hK : ∀ k ∈ K, ∀ w ∈ W, G.Adj k w) : NoCoP3 (G.induce K) := by
  let e : P3ᶜ ↪g G := (SimpleGraph.Embedding.induce W).comp
    (h.antiC7Embedding.comp coP3EmbeddingAntiC7)
  apply noCoP3_of_complete_to_core hfree e K
  intro k hk i
  exact hK k hk (e i) (h.antiC7Embedding (coP3EmbeddingAntiC7 i)).property

/-- The n7.3 separation for an admissible graph, with the multipartite
neighbor-set condition proved from the forbidden induced subgraph. -/
noncomputable def FullHeptagram.compliantSeparation_of_confined_component_admissible
    (F : FinGraph) {W K D : Set (Fin F.order)} {b : W → Fin 7}
    (h : FullHeptagram (F.graph.induce W) b) (hG : Admissible F.graph)
    (hDW : D ⊆ Wᶜ) (hD : (F.graph.induce D).Connected)
    (hN : externalNeighborhood F.graph D ⊆ W ∪ K)
    (hK : ∀ k ∈ K, ∀ w ∈ W, F.graph.Adj k w) (t : Fin 7)
    (hconf : ∀ w : W, (∃ x ∈ D, F.graph.Adj w.val x) → ThreeConsecutive t (b w)) :
    CompliantSeparation F :=
  h.compliantSeparation_of_confined_component F hG.2 hDW hD hN hK
    (h.noCoP3_complete_neighbor_set hG.1 hK) t hconf

end TwoP3
