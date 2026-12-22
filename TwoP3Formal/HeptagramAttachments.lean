import TwoP3Formal.HeptagramNormalization
import TwoP3Formal.Forbidden

/-!
# Vertices attached to a heptagram

`VertexExtension G N` adds one vertex with neighborhood `N` to an arbitrary
graph `G`.  In this module `G` is the entire induced heptagram core, so the bag
map remains total.  No bag is assumed to be a singleton, and adjacency to the
new vertex can vary within each bag.
-/

namespace TwoP3
open SimpleGraph

variable {V : Type*}

/-- Add one vertex, denoted `none`, to `G`, with neighborhood `N`. -/
def VertexExtension (G : SimpleGraph V) (N : V → Prop) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some v => N v
    | some u, none => N u
    | some u, some v => G.Adj u v
  symm := by
    rintro (_ | u) (_ | v) h <;> first | exact h | exact G.symm h
  loopless := by
    rintro (_ | u)
    · exact id
    · exact G.loopless u

/-- Five edges and the five absent chords certify an induced five-cycle.
Injectivity follows from the distinct neighborhoods of the five-cycle. -/
theorem OddHoleFree.no_five_cycle {G : SimpleGraph V} (h : OddHoleFree G)
    (a b c d e : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : ¬G.Adj a c) (had : ¬G.Adj a d) (hbd : ¬G.Adj b d)
    (hbe : ¬G.Adj b e) (hce : ¬G.Adj c e) : False := by
  let f : Fin 5 → V := ![a,b,c,d,e]
  have hrel : ∀ i j, G.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp_all [f, cycleGraph_adj', G.adj_comm] <;> decide
  have htwins : ∀ i j : Fin 5,
      (∀ k, (cycleGraph 5).Adj i k ↔ (cycleGraph 5).Adj j k) → i = j := by decide
  have hinj : Function.Injective f := by
    intro i j hij
    apply htwins i j
    intro k
    rw [← hrel i k, ← hrel j k, hij]
  exact h 5 (by decide) (by decide) ⟨{ toFun := f, inj' := hinj, map_rel_iff' := hrel _ _ }⟩

/-- An explicit six-vertex certificate for the forbidden complement of two
three-vertex paths.  The missing edges are `a-b-c` and `d-e-f`. -/
theorem Admissible.no_co2P3 {G : SimpleGraph V} (h : Admissible G)
    (a b c d e f : V)
    (hac : G.Adj a c) (hdf : G.Adj d f)
    (had : G.Adj a d) (hae : G.Adj a e) (haf : G.Adj a f)
    (hbd : G.Adj b d) (hbe : G.Adj b e) (hbf : G.Adj b f)
    (hcd : G.Adj c d) (hce : G.Adj c e) (hcf : G.Adj c f)
    (hab : ¬G.Adj a b) (hbc : ¬G.Adj b c)
    (hde : ¬G.Adj d e) (hef : ¬G.Adj e f) : False := by
  let r : Fin 3 ⊕ Fin 3 → V := Sum.elim ![a,b,c] ![d,e,f]
  have hrel : ∀ i j, G.Adj (r i) (r j) ↔ forbidden.Adj i j := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp_all [r, forbidden, twoP3, P3, SimpleGraph.compl_adj,
        SimpleGraph.sum, SimpleGraph.fromRel_adj, G.adj_comm] <;> decide
  have htwins : ∀ i j : Fin 3 ⊕ Fin 3,
      (∀ k, forbidden.Adj i k ↔ forbidden.Adj j k) → i = j := by decide
  have hinj : Function.Injective r := by
    intro i j hij
    apply htwins i j
    intro k
    rw [← hrel i k, ← hrel j k, hij]
  exact h.1 ⟨{ toFun := r, inj' := hinj, map_rel_iff' := hrel _ _ }⟩

/-- A three-edge core path whose ends are neighbors and whose interior is
outside the new vertex's neighborhood closes to a forbidden five-hole. -/
theorem VertexExtension.no_neighbor_path3 {G : SimpleGraph V} {N : V → Prop}
    (h : OddHoleFree (VertexExtension G N))
    (u a c v : V) (hu : N u) (hv : N v) (ha : ¬N a) (hc : ¬N c)
    (hua : G.Adj u a) (hac : G.Adj a c) (hcv : G.Adj c v)
    (huc : ¬G.Adj u c) (huv : ¬G.Adj u v) (hav : ¬G.Adj a v) : False := by
  exact h.no_five_cycle none (some u) (some a) (some c) (some v)
    hu hua hac hcv hv ha hc huc huv hav

/-- A bag is occupied by the new vertex's neighborhood. -/
def OccupiedBag (b : V → Fin 7) (N : V → Prop) (i : Fin 7) : Prop :=
  ∃ v, b v = i ∧ N v

/-- The finite set of bags met by the neighborhood. -/
noncomputable def occupiedIndices (b : V → Fin 7) (N : V → Prop) : Finset (Fin 7) := by
  classical
  exact Finset.univ.filter (OccupiedBag b N)

/-- Membership in three consecutive bag indices. -/
def ThreeConsecutive (t i : Fin 7) : Prop := i = t - 1 ∨ i = t ∨ i = t + 1

instance (t i : Fin 7) : Decidable (ThreeConsecutive t i) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The three occupied indices in the definition of a `Y`-vertex. -/
def YSupport (t i : Fin 7) : Prop := i = t ∨ i = t + 3 ∨ i = t - 3

instance (t i : Fin 7) : Decidable (YSupport t i) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The full neighborhood definition of a `Y`-vertex, including the relations
inside the core between its neighbors and its nonneighbors. -/
structure IsYAttachment (G : SimpleGraph V) (b : V → Fin 7) (N : V → Prop)
    (t : Fin 7) : Prop where
  support : ∀ i, OccupiedBag b N i ↔ YSupport t i
  opposite_complete : ∀ u v, b u = t - 3 → N u → b v = t + 3 → N v → G.Adj u v
  plus_misses_minus : ∀ u v, b u = t + 3 → N u → b v = t - 3 → ¬N v → ¬G.Adj u v
  minus_misses_plus : ∀ u v, b u = t - 3 → N u → b v = t + 3 → ¬N v → ¬G.Adj u v
  central_complete : ∀ u v, b u = t → N u →
    (b v = t - 2 ∨ b v = t - 1 ∨ b v = t + 1 ∨ b v = t + 2) → G.Adj u v

private def NearBags (i j : Fin 7) : Prop :=
  j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2

private instance (i j : Fin 7) : Decidable (NearBags i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem separating_indices :
    ∀ t i j : Fin 7, ThreeConsecutive t i → ThreeConsecutive t j → i ≠ j →
      ∃ k l r : Fin 7, NearBags i k ∧ ¬ThreeConsecutive t k ∧ ¬ThreeConsecutive t l ∧
        ((k = r - 2 ∧ j = r + 2) ∨ (j = r - 2 ∧ k = r + 2)) ∧
        (l = r - 3 ∨ l = r ∨ l = r + 3) ∧
        (l = i + 3 ∨ i = l + 3) ∧ (k = j + 3 ∨ j = k + 3) := by
  decide +kernel

private theorem few_occupied_pattern :
    ∀ p : Fin 7 → Bool,
      (Finset.univ.filter (fun i => p i = true)).card ≤ 3 →
      (∀ i, p (i - 2) = true → p (i + 2) = true →
        p (i - 1) = true ∨ p (i + 1) = true) →
      (∃ t, ∀ i, p i = true → ThreeConsecutive t i) ∨
      (∃ t, ∀ i, p i = true ↔ YSupport t i) := by
  decide +kernel

namespace FullHeptagram

variable {G : SimpleGraph V} {b : V → Fin 7} {N : V → Prop}

theorem nonadjacent_of_opposite (h : FullHeptagram G b) (u v : V)
    (hh : b v = b u + 3 ∨ b u = b v + 3) : ¬G.Adj u v := by
  rcases hh with hh | hh
  · exact h.opposite_nonadjacent u v hh
  · exact fun he => h.opposite_nonadjacent v u hh he.symm

/-- If the ends of the three-edge path from Lemma 5.3(ii) are occupied, at
least one of its two internal bags is occupied as well. -/
theorem occupied_between_opposite (h : FullHeptagram G b)
    (hodd : OddHoleFree (VertexExtension G N)) (i : Fin 7)
    (hu : OccupiedBag b N (i - 2)) (hv : OccupiedBag b N (i + 2)) :
    OccupiedBag b N (i - 1) ∨ OccupiedBag b N (i + 1) := by
  classical
  by_contra hn
  obtain ⟨u, hu, hNu⟩ := hu
  obtain ⟨v, hv, hNv⟩ := hv
  obtain ⟨a, c, ha, hc, hua, hac, hcv⟩ := h.three_edge_path i u v hu hv
  have hNa : ¬N a := fun hh => hn (Or.inl ⟨a, ha, hh⟩)
  have hNc : ¬N c := fun hh => hn (Or.inr ⟨c, hc, hh⟩)
  have huc : ¬G.Adj u c := h.nonadjacent_of_opposite u c (Or.inl (by rw [hu,hc]; fin_cases i <;> decide))
  have huv : ¬G.Adj u v := h.nonadjacent_of_opposite u v (Or.inr (by rw [hu,hv]; fin_cases i <;> decide))
  have hav : ¬G.Adj a v := h.nonadjacent_of_opposite a v (Or.inl (by rw [ha,hv]; fin_cases i <;> decide))
  exact VertexExtension.no_neighbor_path3 hodd u a c v hNu hNv hNa hNc hua hac hcv huc huv hav

private theorem misses_near_of_y_support (t : Fin 7)
    (hsupp : ∀ i, OccupiedBag b N i ↔ YSupport t i)
    (i : Fin 7) (hi : i = t - 2 ∨ i = t - 1 ∨ i = t + 1 ∨ i = t + 2)
    (v : V) (hv : b v = i) : ¬N v := by
  intro hNv
  have hy := (hsupp i).mp ⟨v, hv, hNv⟩
  have hdisj : ∀ t i : Fin 7,
      (i = t - 2 ∨ i = t - 1 ∨ i = t + 1 ∨ i = t + 2) → ¬YSupport t i := by decide
  exact hdisj t i hi hy

private theorem central_complete_of_y_support (h : FullHeptagram G b)
    (hodd : OddHoleFree (VertexExtension G N)) (t : Fin 7)
    (hsupp : ∀ i, OccupiedBag b N i ↔ YSupport t i)
    (u v : V) (hu : b u = t) (hNu : N u)
    (hv : b v = t - 2 ∨ b v = t - 1 ∨ b v = t + 1 ∨ b v = t + 2) : G.Adj u v := by
  classical
  have hmiss := misses_near_of_y_support t hsupp
  obtain ⟨np, hnp, hNp⟩ := (hsupp (t + 3)).mpr (Or.inr (Or.inl rfl))
  obtain ⟨nm, hnm, hNm⟩ := (hsupp (t - 3)).mpr (Or.inr (Or.inr rfl))
  have central_right (w : V) (hw : b w = t + 1) : G.Adj u w := by
    by_contra hnuw
    obtain ⟨z, hz, hzw⟩ := (h.linked_distance_two (t - 1)).2 w
      (by convert hw using 1 <;> fin_cases t <;> decide)
    have huz : G.Adj u z := by
      by_contra hnuz
      exact h.miss_triangle (t - 1) z u w hz (by simpa using hu)
        (by convert hw using 1 <;> fin_cases t <;> decide) (fun he => hnuz he.symm) hnuw hzw
    have hnext : BagsComplete G b (t + 2) (t + 3) :=
      (h.complete_consecutive_or_two_later t).resolve_left
        (fun hh => hnuw (hh u w hu hw))
    have hwp : G.Adj w np := by
      have hh := h.complete_two_of_complete_right (t + 1)
        (by simpa [add_assoc] using hnext)
      exact hh w np hw (by simpa [add_assoc] using hnp)
    have hunp : ¬G.Adj u np := h.opposite_nonadjacent u np (by rw [hu,hnp])
    have hznp : ¬G.Adj z np := h.nonadjacent_of_opposite z np
      (Or.inr (by rw [hz,hnp]; fin_cases t <;> decide))
    exact VertexExtension.no_neighbor_path3 hodd u z w np hNu hNp
      (hmiss (t - 1) (Or.inr (Or.inl rfl)) z hz)
      (hmiss (t + 1) (Or.inr (Or.inr (Or.inl rfl))) w hw)
      huz hzw hwp hnuw hunp hznp
  have central_left (w : V) (hw : b w = t - 1) : G.Adj u w := by
    classical
    by_contra hnuw
    obtain ⟨z, hz, hwz⟩ := (h.linked_distance_two (t - 1)).1 w hw
    have hz' : b z = t + 1 := by convert hz using 1 <;> fin_cases t <;> decide
    have huz : G.Adj u z := by
      by_contra hnuz
      exact h.miss_triangle (t - 1) w u z hw (by simpa using hu) hz
        (fun he => hnuw he.symm) hnuz hwz
    have hprev : BagsComplete G b (t - 3) (t - 2) := by
      have hh := (h.complete_consecutive_or_two_later (t - 3)).resolve_right
        (fun hh => hnuw ((hh w u (by convert hw using 1 <;> fin_cases t <;> decide)
          (by convert hu using 1 <;> fin_cases t <;> decide)).symm))
      convert hh using 1 <;> fin_cases t <;> decide
    have hwm : G.Adj w nm := by
      have hh := h.complete_two_of_complete_left (t - 3)
        (by convert hprev using 1 <;> fin_cases t <;> decide)
      exact (hh nm w hnm (by convert hw using 1 <;> fin_cases t <;> decide)).symm
    have hunm : ¬G.Adj u nm := h.nonadjacent_of_opposite u nm
      (Or.inr (by rw [hu,hnm]; fin_cases t <;> decide))
    have hznm : ¬G.Adj z nm := h.nonadjacent_of_opposite z nm
      (Or.inl (by rw [hz',hnm]; fin_cases t <;> decide))
    exact VertexExtension.no_neighbor_path3 hodd u z w nm hNu hNm
      (hmiss (t + 1) (Or.inr (Or.inr (Or.inl rfl))) z hz')
      (hmiss (t - 1) (Or.inr (Or.inl rfl)) w hw)
      huz hwz.symm hwm hnuw hunm hznm
  rcases hv with hv | hv | hv | hv
  · obtain ⟨w, hw, hvw⟩ := (h.linked_consecutive (t - 2)).1 v hv
    have hw' : b w = t - 1 := by convert hw using 1 <;> fin_cases t <;> decide
    exact (h.close_triangle (t - 2) v w u hv hw (by simpa using hu)
      hvw (central_left w hw').symm).symm
  · exact central_left v hv
  · exact central_right v hv
  · obtain ⟨w, hw, hwv⟩ := (h.linked_consecutive (t + 1)).2 v
      (by simpa [add_assoc] using hv)
    exact h.close_triangle t u w v hu hw hv (central_right w hw) hwv

/-- Once the occupied bags have the `Y` shape, odd-hole exclusion forces all
the additional adjacency conditions in the `Y`-vertex definition. -/
theorem isYAttachment_of_support (h : FullHeptagram G b)
    (hodd : OddHoleFree (VertexExtension G N)) (t : Fin 7)
    (hsupp : ∀ i, OccupiedBag b N i ↔ YSupport t i) : IsYAttachment G b N t := by
  classical
  have hmiss := misses_near_of_y_support t hsupp
  obtain ⟨n0, hn0, hN0⟩ := (hsupp t).mpr (Or.inl rfl)
  refine ⟨hsupp, ?_, ?_, ?_, h.central_complete_of_y_support hodd t hsupp⟩
  · intro u v hu hNu hv hNv
    by_contra hnuv
    obtain ⟨w, hw, hwv⟩ := (h.linked_distance_two (t + 1)).2 v
      (by simpa [add_assoc] using hv)
    obtain ⟨z, hz, huz, hwz⟩ := h.common_neighbor (t - 1) (t - 1)
      (Or.inr (Or.inl rfl)) u w (by convert hu using 1 <;> fin_cases t <;> decide)
      (by convert hw using 1 <;> fin_cases t <;> decide)
    have huwn : ¬G.Adj u w := h.nonadjacent_of_opposite u w
      (Or.inr (by rw [hu,hw]; fin_cases t <;> decide))
    have hzv : ¬G.Adj z v := h.nonadjacent_of_opposite z v
      (Or.inr (by rw [hz,hv]; fin_cases t <;> decide))
    exact VertexExtension.no_neighbor_path3 hodd u z w v hNu hNv
      (hmiss (t - 1) (Or.inr (Or.inl rfl)) z hz)
      (hmiss (t + 1) (Or.inr (Or.inr (Or.inl rfl))) w hw)
      huz hwz.symm hwv huwn hnuv hzv
  · intro u v hu hNu hv hNv huv
    obtain ⟨w, hw, h0w, hvw⟩ := h.common_neighbor (t + 2) (t - 1)
      (Or.inl (by fin_cases t <;> decide)) n0 v (by simpa using hn0)
      (by convert hv using 1 <;> fin_cases t <;> decide)
    have hn0v : ¬G.Adj n0 v := h.nonadjacent_of_opposite n0 v
      (Or.inr (by rw [hn0,hv]; fin_cases t <;> decide))
    have hn0u : ¬G.Adj n0 u := h.opposite_nonadjacent n0 u (by rw [hn0,hu])
    have hwu : ¬G.Adj w u := h.nonadjacent_of_opposite w u
      (Or.inr (by rw [hw,hu]; fin_cases t <;> decide))
    exact VertexExtension.no_neighbor_path3 hodd n0 w v u hN0 hNu
      (hmiss (t - 1) (Or.inr (Or.inl rfl)) w hw) hNv
      h0w hvw.symm huv.symm hn0v hn0u hwu
  · intro u v hu hNu hv hNv huv
    obtain ⟨w, hw, hvw, h0w⟩ := h.common_neighbor (t - 2) (t + 1)
      (Or.inr (Or.inr (by fin_cases t <;> decide))) v n0
      (by convert hv using 1 <;> fin_cases t <;> decide) (by simpa using hn0)
    have hn0v : ¬G.Adj n0 v := h.opposite_nonadjacent n0 v (by rw [hn0,hv])
    have hn0u : ¬G.Adj n0 u := h.nonadjacent_of_opposite n0 u
      (Or.inr (by rw [hn0,hu]; fin_cases t <;> decide))
    have hwu : ¬G.Adj w u := h.opposite_nonadjacent w u
      (by rw [hw,hu]; fin_cases t <;> decide)
    exact VertexExtension.no_neighbor_path3 hodd n0 w v u hN0 hNu
      (hmiss (t + 1) (Or.inr (Or.inr (Or.inl rfl))) w hw) hNv
      h0w hvw.symm huv.symm hn0v hn0u hwu

/-- The pairwise completeness part of manuscript Lemma 5.4(iii) (label `6.1`),
for any neighborhood already confined to three consecutive bags. -/
theorem consecutive_neighbor_parts_complete (h : FullHeptagram G b)
    (hodd : OddHoleFree (VertexExtension G N)) (t : Fin 7)
    (hsupp : ∀ v, N v → ThreeConsecutive t (b v))
    (u v : V) (hu : N u) (hv : N v) (hij : b u ≠ b v) : G.Adj u v := by
  classical
  by_contra huv
  obtain ⟨k, l, r, hik, hnk, hnl, hr, hl, hil, hjk⟩ :=
    separating_indices t (b u) (b v) (hsupp u hu) (hsupp v hv) hij
  obtain ⟨a, ha, hua⟩ := (h.linked_of_near (b u) k hik).1 u rfl
  have hna : ¬N a := fun hh => hnk (ha ▸ hsupp a hh)
  have hcommon : ∃ c, b c = l ∧ G.Adj a c ∧ G.Adj v c := by
    rcases hr with ⟨hkr, hjr⟩ | ⟨hjr, hkr⟩
    · exact h.common_neighbor r l hl a v (ha.trans hkr) hjr
    · obtain ⟨c, hc, hvc, hac⟩ := h.common_neighbor r l hl v a hjr (ha.trans hkr)
      exact ⟨c, hc, hac, hvc⟩
  obtain ⟨c, hc, hac, hvc⟩ := hcommon
  have hnc : ¬N c := fun hh => hnl (hc ▸ hsupp c hh)
  have huc : ¬G.Adj u c := by
    rcases hil with he | he
    · exact h.opposite_nonadjacent u c (hc.trans he)
    · exact fun hh => h.opposite_nonadjacent c u (by rw [hc]; exact he) hh.symm
  have hav : ¬G.Adj a v := by
    rcases hjk with he | he
    · exact fun hh => h.opposite_nonadjacent v a (ha.trans he) hh.symm
    · exact h.opposite_nonadjacent a v (by rw [ha]; exact he)
  exact VertexExtension.no_neighbor_path3 hodd u a c v hu hv hna hnc hua hac hvc.symm huc huv hav

/-- The entire at-most-three-bags branch of Appendix A.1, for arbitrary
nonempty stable bags.  Both alternatives include their required completeness
conditions; this is not merely a classification of occupied indices. -/
theorem attachment_of_at_most_three (h : FullHeptagram G b)
    (hodd : OddHoleFree (VertexExtension G N))
    (hfew : (occupiedIndices b N).card ≤ 3) :
    (∃ t, IsYAttachment G b N t) ∨
    (∃ t, (∀ v, N v → ThreeConsecutive t (b v)) ∧
      ∀ u v, N u → N v → b u ≠ b v → G.Adj u v) := by
  classical
  let p : Fin 7 → Bool := fun i => decide (OccupiedBag b N i)
  have hp : (Finset.univ.filter (fun i => p i = true)).card ≤ 3 := by
    simpa [p, occupiedIndices] using hfew
  have hbetween : ∀ i, p (i - 2) = true → p (i + 2) = true →
      p (i - 1) = true ∨ p (i + 1) = true := by
    simpa [p] using h.occupied_between_opposite hodd
  rcases few_occupied_pattern p hp hbetween with ⟨t, ht⟩ | ⟨t, ht⟩
  · right
    have hsupp : ∀ v, N v → ThreeConsecutive t (b v) := by
      intro v hv
      apply ht (b v)
      simpa [p] using (show OccupiedBag b N (b v) from ⟨v, rfl, hv⟩)
    exact ⟨t, hsupp, h.consecutive_neighbor_parts_complete hodd t hsupp⟩
  · left
    exact ⟨t, h.isYAttachment_of_support hodd t (by simpa [p] using ht)⟩

end FullHeptagram
end TwoP3
