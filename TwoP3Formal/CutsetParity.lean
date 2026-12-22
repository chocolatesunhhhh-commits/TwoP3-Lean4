import TwoP3Formal.PathParity
import TwoP3Formal.SemiHarmonious
import TwoP3Formal.ComponentGluing
import TwoP3Formal.Multipartite

/-!
# The two-component parity criterion

Two induced paths with common nonadjacent endpoints and anticomplete,
disjoint interiors form an induced cycle. Odd-hole exclusion therefore
forces equal parity. Two components seen by every boundary vertex turn an
existential parity witness into the universal semi-harmonious condition.
-/

namespace TwoP3

open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V}

/-- The interior vertices of a walk lie in a specified set. -/
def InteriorIn {u v : V} (p : G.Walk u v) (S : Set V) : Prop :=
  ∀ i, 0 < i → i < p.length → p.getVert i ∈ S

/-- Two paths have disjoint, anticomplete interiors. -/
def SeparatedInteriors {u v : V} (p q : G.Walk u v) : Prop :=
  ∀ i j, 0 < i → i < p.length → 0 < j → j < q.length →
    p.getVert i ≠ q.getVert j ∧ ¬G.Adj (p.getVert i) (q.getVert j)

def twoPathVertex {u v : V} (p q : G.Walk u v) (i : Fin (p.length + q.length)) : V :=
  if i.val ≤ p.length then p.getVert i.val else q.getVert (p.length + q.length - i.val)

/-- Joining the two paths gives an explicit induced-cycle embedding. -/
def twoPathEmbedding {u v : V} (p q : G.Walk u v)
    (hp : InducedWalk p) (hq : InducedWalk q)
    (hp2 : 2 ≤ p.length) (hq2 : 2 ≤ q.length) (hsep : SeparatedInteriors p q) :
    cycleGraph (p.length + q.length) ↪g G := by
  have hne : ∀ i j, i ≤ p.length → 0 < j → j < q.length → p.getVert i ≠ q.getVert j := by
    intro i j hi hj0 hjl heq
    by_cases hi0 : i = 0
    · subst i
      have heq' : q.getVert 0 = q.getVert j := by simpa using heq
      have hh := hq.1.getVert_injOn (Nat.zero_le _) hjl.le heq'
      omega
    by_cases hil : i = p.length
    · subst i
      have heq' : q.getVert q.length = q.getVert j := by simpa using heq
      have hh := hq.1.getVert_injOn (show q.length ≤ q.length from le_rfl) hjl.le heq'
      omega
    · exact (hsep i j (by omega) (by omega) hj0 hjl).1 heq
  have hcross : ∀ i j, i ≤ p.length → p.length < j → j < p.length + q.length →
      (G.Adj (p.getVert i) (q.getVert (p.length + q.length - j)) ↔
        (i = 0 ∧ j + 1 = p.length + q.length) ∨ (i = p.length ∧ j = p.length + 1)) := by
    intro i j hi hj hjs
    have hj0 : 0 < p.length + q.length - j := by omega
    have hjq : p.length + q.length - j < q.length := by omega
    by_cases hi0 : i = 0
    · subst i
      have hh := hq.adj_iff (Nat.zero_le q.length) hjq.le
      simpa only [SimpleGraph.Walk.getVert_zero] using (show
        G.Adj (q.getVert 0) (q.getVert (p.length + q.length - j)) ↔
        (0 = 0 ∧ j + 1 = p.length + q.length) ∨
          (0 = p.length ∧ j = p.length + 1) from by rw [hh]; omega)
    by_cases hil : i = p.length
    · subst i
      have hh := hq.adj_iff le_rfl hjq.le
      simpa only [SimpleGraph.Walk.getVert_length] using (show
        G.Adj (q.getVert q.length) (q.getVert (p.length + q.length - j)) ↔
        (p.length = 0 ∧ j + 1 = p.length + q.length) ∨
          (p.length = p.length ∧ j = p.length + 1) from by rw [hh]; omega)
    · have hn := (hsep i (p.length + q.length - j) (by omega) (by omega) hj0 hjq).2
      simp [hn, hi0, hil]
  refine { toFun := twoPathVertex p q, inj' := ?_, map_rel_iff' := ?_ }
  · intro i j hij
    change (if i.val ≤ p.length then p.getVert i.val else q.getVert (p.length + q.length - i.val)) =
      (if j.val ≤ p.length then p.getVert j.val else q.getVert (p.length + q.length - j.val)) at hij
    have hi' := i.isLt
    have hj' := j.isLt
    by_cases hi : i.val ≤ p.length <;> by_cases hj : j.val ≤ p.length
    · simp only [hi, hj, if_true] at hij
      exact Fin.ext (hp.1.getVert_injOn hi hj hij)
    · simp only [hi, hj, if_true, if_false] at hij
      exact False.elim (hne i.val (p.length + q.length - j.val) hi (by omega) (by omega) hij)
    · simp only [hi, hj, if_true, if_false] at hij
      exact False.elim (hne j.val (p.length + q.length - i.val) hj (by omega) (by omega) hij.symm)
    · simp only [hi, hj, if_false] at hij
      have hh := hq.1.getVert_injOn
        (show p.length + q.length - i.val ≤ q.length by omega)
        (show p.length + q.length - j.val ≤ q.length by omega) hij
      exact Fin.ext (by omega)
  · intro i j
    rw [cycleGraph_adj_nat (by omega)]
    change G.Adj
      (if i.val ≤ p.length then p.getVert i.val else q.getVert (p.length + q.length - i.val))
      (if j.val ≤ p.length then p.getVert j.val else q.getVert (p.length + q.length - j.val)) ↔ _
    have hi' := i.isLt
    have hj' := j.isLt
    by_cases hi : i.val ≤ p.length <;> by_cases hj : j.val ≤ p.length
    · simp only [hi, hj, if_true, hp.adj_iff hi hj]
      omega
    · simp only [hi, hj, if_true, if_false]
      rw [hcross i.val j.val hi (by omega) hj']
      omega
    · simp only [hi, hj, if_true, if_false]
      rw [G.adj_comm, hcross j.val i.val hj (by omega) hi']
      omega
    · simp only [hi, hj, if_false]
      rw [hq.adj_iff (by omega) (by omega)]
      omega

/-- In an odd-hole-free graph, two induced paths whose union is a hole have
the same parity. The nonadjacent distinct ends force both lengths to be at
least two, so an odd union would have length at least five. -/
theorem OddHoleFree.paths_same_parity (hG : OddHoleFree G) {u v : V}
    (hne : u ≠ v) (hnadj : ¬G.Adj u v) (p q : G.Walk u v)
    (hp : InducedWalk p) (hq : InducedWalk q) (hsep : SeparatedInteriors p q) :
    Even p.length ↔ Even q.length := by
  have hp2 : 2 ≤ p.length := by
    have hn0 : p.length ≠ 0 := fun h => hne (p.eq_of_length_eq_zero h)
    have hn1 : p.length ≠ 1 := fun h => hnadj (p.adj_of_length_eq_one h)
    omega
  have hq2 : 2 ≤ q.length := by
    have hn0 : q.length ≠ 0 := fun h => hne (q.eq_of_length_eq_zero h)
    have hn1 : q.length ≠ 1 := fun h => hnadj (q.adj_of_length_eq_one h)
    omega
  by_contra hpar
  have ho : Odd (p.length + q.length) := by
    rw [← Nat.not_even_iff_odd, Nat.even_add]
    exact hpar
  have hn : 5 ≤ p.length + q.length := by
    obtain ⟨k, hk⟩ := ho
    omega
  exact hG _ hn ho ⟨twoPathEmbedding p q hp hq hp2 hq2 hsep⟩

/-- A vertex set is one component outside `X`: it is connected, lies outside
`X`, and no edge leaves it without entering `X`. -/
structure ClosedConnectedRegion (G : SimpleGraph V) (X D : Set V) : Prop where
  outside : D ⊆ Xᶜ
  connected : (G.induce D).Connected
  closed : ∀ ⦃u v : V⦄, u ∈ D → v ∉ X → G.Adj u v → v ∈ D

theorem ClosedConnectedRegion.saturated {X D : Set V} (hD : ClosedConnectedRegion G X D)
    {u v : V} (hu : u ∉ X) (hv : v ∉ X) (h : G.Adj u v) : u ∈ D ↔ v ∈ D :=
  ⟨fun hd => hD.closed hd hv h, fun hd => hD.closed hd hu h.symm⟩

/-- All internal vertices of a path outside the boundary are in the same
component; membership can be checked at its first internal vertex. -/
theorem ClosedConnectedRegion.interior_mem_iff {X D : Set V} (hD : ClosedConnectedRegion G X D)
    {u v : V} (p : G.Walk u v) (hout : InteriorOutside p X)
    (i : ℕ) (hi0 : 0 < i) (hil : i < p.length) :
    p.getVert i ∈ D ↔ p.getVert 1 ∈ D := by
  revert hi0 hil
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro hi0 hil
    by_cases hi : i = 0
    · subst i
      rfl
    · have hstep := hD.saturated (hout i (by omega) (by omega))
        (hout (i + 1) hi0 hil) (p.adj_getVert_succ (by omega))
      exact hstep.symm.trans (ih (by omega) (by omega))

theorem ClosedConnectedRegion.anticomplete {X D E : Set V}
    (hD : ClosedConnectedRegion G X D) (hE : ClosedConnectedRegion G X E) (hDE : Disjoint D E)
    {u v : V} (hu : u ∈ D) (hv : v ∈ E) : ¬G.Adj u v := by
  intro h
  exact Set.disjoint_left.mp hDE (hD.closed hu (hE.outside hv) h) hv

theorem separatedInteriors_of_components {X D E : Set V}
    (hD : ClosedConnectedRegion G X D) (hE : ClosedConnectedRegion G X E) (hDE : Disjoint D E)
    {u v : V} {p q : G.Walk u v} (hp : InteriorIn p D) (hq : InteriorIn q E) :
    SeparatedInteriors p q := by
  intro i j hi0 hil hj0 hjl
  have hi := hp i hi0 hil
  have hj := hq j hj0 hjl
  exact ⟨fun heq => Set.disjoint_left.mp hDE hi (heq.symm ▸ hj),
    hD.anticomplete hE hDE hi hj⟩

/-- Neighboring a connected set at both ends supplies an induced path
through that set. The shortest-path construction proves that its internal
vertices do not return to either endpoint. -/
theorem induced_path_through_connected (D : Set V) (hD : (G.induce D).Preconnected)
    {u v : V} (hu : ∃ x ∈ D, G.Adj u x) (hv : ∃ y ∈ D, G.Adj v y) :
    ∃ p : G.Walk u v, InducedWalk p ∧ InteriorIn p D := by
  let T := D ∪ {u, v}
  let H := G.induce T
  let u' : T := ⟨u, by simp [T]⟩
  let v' : T := ⟨v, by simp [T]⟩
  let inclusion : G.induce D →g H :=
    ⟨fun x => ⟨x.val, Or.inl x.property⟩, fun h => h⟩
  obtain ⟨x, hx, hux⟩ := hu
  obtain ⟨y, hy, hvy⟩ := hv
  have hux' : H.Adj u' (inclusion ⟨x, hx⟩) := hux
  have hyv' : H.Adj (inclusion ⟨y, hy⟩) v' := hvy.symm
  have hr : H.Reachable u' v' := hux'.reachable.trans
    (((hD ⟨x, hx⟩ ⟨y, hy⟩).map inclusion).trans hyv'.reachable)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hpind := inducedWalk_of_length_eq_dist p hp
  let q := p.map (SimpleGraph.Embedding.induce T).toHom
  refine ⟨q, hpind.map (SimpleGraph.Embedding.induce T), ?_⟩
  intro i hi0 hil
  have hil' : i < p.length := by simpa [q] using hil
  have hm := (p.getVert i).property
  have hgoal : (p.getVert i).val ∈ D := by
    rcases hm with hd | huv
    · exact hd
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huv
      rcases huv with hu | hv
      · have heq : p.getVert i = u' := Subtype.ext hu
        have hh := (hpind.1.getVert_eq_start_iff hil'.le).mp heq
        omega
      · have heq : p.getVert i = v' := Subtype.ext hv
        have hh := (hpind.1.getVert_eq_end_iff hil'.le).mp heq
        omega
  simpa [q] using hgoal

/-- Two boundary-complete components force all induced paths outside the
boundary, between the same nonadjacent endpoints, to have equal parity. -/
theorem OddHoleFree.path_parity_unique_of_two_components
    (hG : OddHoleFree G) {X D E : Set V}
    (hD : ClosedConnectedRegion G X D) (hE : ClosedConnectedRegion G X E) (hDE : Disjoint D E)
    {u v : V} (hne : u ≠ v) (hnadj : ¬G.Adj u v)
    (huD : ∃ x ∈ D, G.Adj u x) (hvD : ∃ x ∈ D, G.Adj v x)
    (huE : ∃ x ∈ E, G.Adj u x) (hvE : ∃ x ∈ E, G.Adj v x)
    (p q : G.Walk u v) (hp : InducedWalk p) (hq : InducedWalk q)
    (hpout : InteriorOutside p X) (hqout : InteriorOutside q X) :
    Even p.length ↔ Even q.length := by
  obtain ⟨r, hr, hrD⟩ := induced_path_through_connected D hD.connected.preconnected huD hvD
  obtain ⟨s, hs, hsE⟩ := induced_path_through_connected E hE.connected.preconnected huE hvE
  have hrs : Even r.length ↔ Even s.length := hG.paths_same_parity hne hnadj r s hr hs
    (separatedInteriors_of_components hD hE hDE hrD hsE)
  have compare : ∀ t : G.Walk u v, InducedWalk t → InteriorOutside t X →
      (Even t.length ↔ Even r.length) := by
    intro t ht htout
    by_cases htD : t.getVert 1 ∈ D
    · have htIn : InteriorIn t D := fun i hi0 hil =>
        (hD.interior_mem_iff t htout i hi0 hil).mpr htD
      exact (hG.paths_same_parity hne hnadj t s ht hs
        (separatedInteriors_of_components hD hE hDE htIn hsE)).trans hrs.symm
    · have hsep : SeparatedInteriors t r := by
        intro i j hi0 hil hj0 hjl
        have hiD : t.getVert i ∉ D := fun h =>
          htD ((hD.interior_mem_iff t htout i hi0 hil).mp h)
        have hjD := hrD j hj0 hjl
        refine ⟨fun heq => hiD (heq.symm ▸ hjD), ?_⟩
        intro hadj
        exact hiD (hD.closed hjD (htout i hi0 hil) hadj.symm)
      exact hG.paths_same_parity hne hnadj t r ht hr hsep
  exact (compare p hp hpout).trans (compare q hq hqout).symm

/-- Actual connected-component supports satisfy the explicit closed-region
conditions used in the path argument. -/
theorem outsidePart_closedConnectedRegion (X : Set V) (c : OutsideComponent G X) :
    ClosedConnectedRegion G X (outsidePart G X c) := by
  refine ⟨fun _ hv => outsidePart_not_mem_core hv, ?_, ?_⟩
  · let f : (G.induce Xᶜ).induce c.supp →g G.induce (outsidePart G X c) :=
      ⟨fun v => ⟨v.val.val, v.val.property, v.property⟩, fun h => h⟩
    have hsurj : Function.Surjective f := by
      intro v
      obtain ⟨hv, hc⟩ := v.property
      exact ⟨⟨⟨v.val, hv⟩, hc⟩, Subtype.ext rfl⟩
    exact SimpleGraph.Connected.map f hsurj c.connected_induce_supp
  · intro u v hu hv hadj
    obtain ⟨huX, huc⟩ := hu
    refine ⟨hv, ?_⟩
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (G.induce Xᶜ).Adj ⟨u, huX⟩ ⟨v, hv⟩ from hadj)).symm.trans huc

/-- Lemma 2.2 with explicit closed connected regions. The same-part
stability assumption handles length-one paths, and parity witnesses are
needed only for distinct nonadjacent endpoints. -/
theorem semiHarmonious_of_two_regions (hG : OddHoleFree G) (X : I → Set V)
    (hnonempty : ∀ i, (X i).Nonempty)
    (hdisjoint : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hstable : ∀ i, ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X i → ¬G.Adj u v)
    (hcomplete : CompleteParts G X ∨ ∃ a b, a ≠ b ∧ CompleteExceptPair G X a b)
    (D E : Set V)
    (hD : ClosedConnectedRegion G (⋃ i, X i) D)
    (hE : ClosedConnectedRegion G (⋃ i, X i) E) (hDE : Disjoint D E)
    (hseenD : ∀ u, u ∈ ⋃ i, X i → ∃ v ∈ D, G.Adj u v)
    (hseenE : ∀ u, u ∈ ⋃ i, X i → ∃ v ∈ E, G.Adj u v)
    (hwitness : ∀ i j, ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X j → u ≠ v → ¬G.Adj u v →
      ∃ p : G.Walk u v, InducedWalk p ∧ InteriorOutside p (⋃ k, X k) ∧
        (Even p.length ↔ i = j)) : SemiHarmoniousPartition G X := by
  refine ⟨hnonempty, hdisjoint, ?_, hcomplete⟩
  intro i j u v hu hv p hp hout
  by_cases huv : u = v
  · have hij : i = j := by
      by_contra hij
      exact Set.disjoint_left.mp (hdisjoint hij) hu (huv.symm ▸ hv)
    have hh := hp.1.getVert_injOn (show 0 ≤ p.length from Nat.zero_le _)
      (show p.length ≤ p.length from le_rfl) (by simpa using huv)
    have hl : p.length = 0 := hh.symm
    simp [hl, hij]
  by_cases hadj : G.Adj u v
  · have hij : i ≠ j := by
      intro hij
      subst j
      exact hstable i hu hv hadj
    have hl := hp.length_eq_one_of_adj hadj
    simp [hl, hij]
  · obtain ⟨q, hq, hqout, hqpar⟩ := hwitness i j hu hv huv hadj
    have huX : u ∈ ⋃ k, X k := Set.mem_iUnion.mpr ⟨i, hu⟩
    have hvX : v ∈ ⋃ k, X k := Set.mem_iUnion.mpr ⟨j, hv⟩
    exact (hG.path_parity_unique_of_two_components hD hE hDE huv hadj
      (hseenD u huX) (hseenD v hvX) (hseenE u huX) (hseenE v hvX)
      p q hp hq hout hqout).trans hqpar

/-- Lemma 2.2 stated using actual components of `G - ⋃ i, X i`, as in the
manuscript. The existential witness condition is promoted to the universal
parity field of a semi-harmonious partition. -/
theorem semiHarmonious_of_two_components (hG : OddHoleFree G) (X : I → Set V)
    (hnonempty : ∀ i, (X i).Nonempty)
    (hdisjoint : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hstable : ∀ i, ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X i → ¬G.Adj u v)
    (hcomplete : CompleteParts G X ∨ ∃ a b, a ≠ b ∧ CompleteExceptPair G X a b)
    (c d : OutsideComponent G (⋃ i, X i)) (hcd : c ≠ d)
    (hseenC : ∀ u, u ∈ ⋃ i, X i → ∃ v ∈ outsidePart G (⋃ i, X i) c, G.Adj u v)
    (hseenD : ∀ u, u ∈ ⋃ i, X i → ∃ v ∈ outsidePart G (⋃ i, X i) d, G.Adj u v)
    (hwitness : ∀ i j, ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X j → u ≠ v → ¬G.Adj u v →
      ∃ p : G.Walk u v, InducedWalk p ∧ InteriorOutside p (⋃ k, X k) ∧
        (Even p.length ↔ i = j)) : SemiHarmoniousPartition G X := by
  apply semiHarmonious_of_two_regions hG X hnonempty hdisjoint hstable hcomplete
    (outsidePart G (⋃ i, X i) c) (outsidePart G (⋃ i, X i) d)
    (outsidePart_closedConnectedRegion _ c) (outsidePart_closedConnectedRegion _ d)
    ?_ hseenC hseenD hwitness
  exact Set.disjoint_left.mpr (fun _ hc hd => hcd (outsidePart_index_unique hc hd))

/-- A common neighbor outside the boundary supplies an even induced path
of length two between distinct nonadjacent boundary vertices. -/
theorem common_neighbor_induced_path {Y : Set V} {u v z : V}
    (hne : u ≠ v) (hnadj : ¬G.Adj u v)
    (huz : G.Adj u z) (hvz : G.Adj v z) (hz : z ∉ Y) :
    ∃ p : G.Walk u v, InducedWalk p ∧ InteriorOutside p Y ∧ p.length = 2 := by
  let p : G.Walk u v := .cons huz (.cons hvz.symm .nil)
  have hp : InducedWalk p := by
    refine ⟨?_, ?_⟩
    · simp [p, SimpleGraph.Walk.cons_isPath_iff, hne, huz.ne, hvz.ne.symm]
    · intro i j hi hj hadj
      have hi' : i ≤ 2 := hi
      have hj' : j ≤ 2 := hj
      interval_cases i <;> interval_cases j <;>
        simp_all [p, SimpleGraph.Walk.getVert, G.adj_comm] <;> omega
  refine ⟨p, hp, ?_, rfl⟩
  intro i hi0 hil
  have hi : i = 1 := by change i < 2 at hil; omega
  subst i
  exact hz

/-- Convert the stable fibers of a finite multipartite presentation on an
induced set into ambient vertex sets. -/
def MultipartitePresentation.ambientParts {Y : Set V}
    (p : MultipartitePresentation (G.induce Y)) (i : Fin p.parts) : Set V :=
  {v | ∃ hv : v ∈ Y, p.bag ⟨v, hv⟩ = i}

theorem MultipartitePresentation.ambientParts_union {Y : Set V}
    (p : MultipartitePresentation (G.induce Y)) : (⋃ i, p.ambientParts i) = Y := by
  ext v
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact hi.choose
  · intro hv
    exact Set.mem_iUnion.mpr ⟨p.bag ⟨v, hv⟩, hv, rfl⟩

theorem MultipartitePresentation.ambientParts_nonempty {Y : Set V}
    (p : MultipartitePresentation (G.induce Y)) (i : Fin p.parts) :
    (p.ambientParts i).Nonempty := by
  obtain ⟨v, hv⟩ := p.bag_surjective i
  exact ⟨v.val, v.property, hv⟩

theorem MultipartitePresentation.ambientParts_complete {Y : Set V}
    (p : MultipartitePresentation (G.induce Y)) : CompleteParts G p.ambientParts := by
  intro i j hij u v hu hv
  obtain ⟨huY, hui⟩ := hu
  obtain ⟨hvY, hvj⟩ := hv
  change (G.induce Y).Adj ⟨u, huY⟩ ⟨v, hvY⟩
  rw [p.graph_eq]
  change p.bag ⟨u, huY⟩ ≠ p.bag ⟨v, hvY⟩
  simpa only [hui, hvj] using hij

theorem MultipartitePresentation.ambientParts_stable {Y : Set V}
    (p : MultipartitePresentation (G.induce Y)) (i : Fin p.parts)
    {u v : V} (hu : u ∈ p.ambientParts i) (hv : v ∈ p.ambientParts i) : ¬G.Adj u v := by
  obtain ⟨huY, hui⟩ := hu
  obtain ⟨hvY, hvi⟩ := hv
  change ¬(G.induce Y).Adj ⟨u, huY⟩ ⟨v, hvY⟩
  rw [p.graph_eq]
  change ¬p.bag ⟨u, huY⟩ ≠ p.bag ⟨v, hvY⟩
  simp only [hui, hvi, ne_eq, not_true_eq_false, not_false_eq_true]

/-- A complete multipartite boundary with common-neighbor witnesses is
harmonious when two outside components both see the entire boundary. This
packages the cutset argument used for the T11 attachment theorem. -/
theorem harmonious_of_noCoP3_two_regions [Finite V]
    (hG : OddHoleFree G) (Y D E : Set V) (hY : NoCoP3 (G.induce Y))
    (hD : ClosedConnectedRegion G Y D) (hE : ClosedConnectedRegion G Y E)
    (hDE : Disjoint D E)
    (hseenD : ∀ u, u ∈ Y → ∃ v ∈ D, G.Adj u v)
    (hseenE : ∀ u, u ∈ Y → ∃ v ∈ E, G.Adj u v)
    (hcommon : ∀ u, u ∈ Y → ∀ v, v ∈ Y → u ≠ v → ¬G.Adj u v →
      ∃ z, z ∉ Y ∧ G.Adj u z ∧ G.Adj v z) :
    ∃ (m : ℕ) (X : Fin m → Set V), (⋃ i, X i) = Y ∧ HarmoniousPartition G X := by
  let parts := multipartite_of_noCoP3 (G.induce Y) hY
  refine ⟨parts.parts, parts.ambientParts, parts.ambientParts_union,
    parts.ambientParts_nonempty, parts.ambientParts_complete, ?_⟩
  intro i u v hu hv p hp hout
  have huY : u ∈ Y := hu.choose
  have hvY : v ∈ Y := hv.choose
  by_cases huv : u = v
  · have hh := hp.1.getVert_injOn (show 0 ≤ p.length from Nat.zero_le _)
      (show p.length ≤ p.length from le_rfl) (by simpa using huv)
    simp [hh.symm]
  · have hnadj := parts.ambientParts_stable i hu hv
    obtain ⟨z, hz, huz, hvz⟩ := hcommon u huY v hvY huv hnadj
    obtain ⟨q, hq, hqout, hqlen⟩ := common_neighbor_induced_path huv hnadj huz hvz hz
    have hpout : InteriorOutside p Y := by rwa [parts.ambientParts_union] at hout
    have hh := hG.path_parity_unique_of_two_components hD hE hDE huv hnadj
      (hseenD u huY) (hseenD v hvY) (hseenE u huY) (hseenE v hvY)
      p q hp hq hpout hqout
    exact hh.mpr (by simp [hqlen])

/-- Chromatic maximum for any separation with the multipartite boundary
from the preceding theorem. -/
theorem chromaticNumber_eq_max_of_noCoP3_two_regions [Finite V]
    (hG : OddHoleFree G) (Y D E : Set V) (hY : NoCoP3 (G.induce Y))
    (hD : ClosedConnectedRegion G Y D) (hE : ClosedConnectedRegion G Y E)
    (hDE : Disjoint D E)
    (hseenD : ∀ u, u ∈ Y → ∃ v ∈ D, G.Adj u v)
    (hseenE : ∀ u, u ∈ Y → ∃ v ∈ E, G.Adj u v)
    (hcommon : ∀ u, u ∈ Y → ∀ v, v ∈ Y → u ≠ v → ¬G.Adj u v →
      ∃ z, z ∉ Y ∧ G.Adj u z ∧ G.Adj v z)
    {A B : Set V} (hcover : ∀ v, v ∈ A ∨ v ∈ B)
    (hsep : SeparatedSides G A B) (hcut : A ∩ B = Y) :
    G.chromaticNumber = max (G.induce A).chromaticNumber (G.induce B).chromaticNumber := by
  obtain ⟨m, X, hXY, hX⟩ := harmonious_of_noCoP3_two_regions hG Y D E hY hD hE hDE
    hseenD hseenE hcommon
  exact hX.chromaticNumber_eq_max hcover hsep (hcut.trans hXY.symm)

end TwoP3
