import TwoP3Formal.HeptagramComponentParity
import TwoP3Formal.NoTailGeometry
import TwoP3Formal.TailConfinement
import TwoP3Formal.TailNeighborhood
import TwoP3Formal.UniqueTail

/-!
# Paths between a core bag and a V-vertex

The central-bag path theorem is Lemma n7.5. Its geometric proof uses the
precise neighborhood confinement and near-bag exclusion conclusions of
the two preceding path lemmas. Every parity conclusion is obtained by
closing the actual induced path in the ambient graph.
-/

namespace TwoP3
open SimpleGraph FullHeptagram

variable {V : Type*} {G : SimpleGraph V}

/-- A shortest path from a vertex neighboring a connected set to one of
its vertices has every vertex after the first inside that set. -/
theorem induced_path_to_connected (X : Set V) (hX : (G.induce X).Preconnected)
    {u v : V} (hu : ∃ x ∈ X, G.Adj u x) (hv : v ∈ X) :
    ∃ p : G.Walk u v, InducedWalk p ∧
      ∀ k, 0 < k → k ≤ p.length → p.getVert k ∈ X := by
  let S := X ∪ {u}
  let u' : S := ⟨u, Or.inr rfl⟩
  let v' : S := ⟨v, Or.inl hv⟩
  let f : G.induce X →g G.induce S :=
    ⟨fun x => ⟨x.val, Or.inl x.property⟩, fun hh => hh⟩
  obtain ⟨x, hx, hux⟩ := hu
  have hr : (G.induce S).Reachable u' v' :=
    (show (G.induce S).Adj u' (f ⟨x, hx⟩) from hux).reachable.trans
      ((hX ⟨x, hx⟩ ⟨v, hv⟩).map f)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hpind := inducedWalk_of_length_eq_dist p hp
  let q := p.map (SimpleGraph.Embedding.induce S).toHom
  refine ⟨q, hpind.map (SimpleGraph.Embedding.induce S), ?_⟩
  intro k hk0 hkl
  have hkl' : k ≤ p.length := by simpa [q] using hkl
  have hm : (p.getVert k).val ∈ X := by
    rcases (p.getVert k).property with hx | hu
    · exact hx
    · have heq : p.getVert k = u' := Subtype.ext hu
      have hk := (hpind.1.getVert_eq_start_iff hkl').mp heq
      omega
  simpa [q] using hm

namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- The non-V endpoint corollary of the specified-tail path obstruction.
This is a proposition describing that preceding lemma, not an axiom. -/
def NonVNearPathObstruction (H : HeptagramBagSystem G) : Prop :=
  ∀ {u v : V} {t : Fin 7} (p : G.Walk u v), InducedWalk p → H.IsVVertex t u →
    (∀ k, 0 < k → k ≤ p.length → p.getVert k ∉ H.carrier ∧
      ¬H.IsCompleteVertex (p.getVert k) ∧ ∀ j, ¬H.IsVVertex j (p.getVert k)) →
    (H.MeetsBag v (t - 1) ∨ H.MeetsBag v (t + 1)) → False

/-- A connected non-V region adjacent to a V-vertex cannot see either
near bag: a shortest path would violate the preceding path obstruction. -/
theorem nonV_region_misses_near (H : HeptagramBagSystem G)
    (hblock : H.NonVNearPathObstruction) {X : Set V} (hX : (G.induce X).Connected)
    (hXV : ∀ x ∈ X, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧
      ∀ j, ¬H.IsVVertex j x)
    {t : Fin 7} {v : V} (hv : H.IsVVertex t v) (hvX : ∃ x ∈ X, G.Adj v x) :
    ∀ x ∈ X, ∀ w : H.carrier,
      (H.bag w = t - 1 ∨ H.bag w = t + 1) → ¬G.Adj x w := by
  intro x hx w hw hxw
  obtain ⟨p, hp, hpX⟩ := induced_path_to_connected X hX.preconnected hvX hx
  apply hblock p hp hv (fun k hk0 hkl => hXV _ (hpX k hk0 hkl))
  rcases hw with hw | hw
  · exact Or.inl ⟨w, hw, hxw⟩
  · exact Or.inr ⟨w, hw, hxw⟩

private theorem confined_central_misses_opposite : ∀ r t i : Fin 7,
    ThreeConsecutive r t → (i = t - 3 ∨ i = t + 3) → ¬ThreeConsecutive r i := by
  decide +kernel

private theorem central_closure_indices : ∀ t j : Fin 7,
    (j = t - 1 ∨ j = t + 1) → ∃ s k,
      (s = t - 3 ∨ s = t + 3) ∧ (k = t - 1 ∨ k = t + 1) ∧
      ((j = t - 1 ∧ k = t + 1) ∨ (k = t - 1 ∧ j = t + 1)) ∧
      HeptaNear j k ∧ HeptaOpposite s k ∧
      (∀ e, ForcedComplete e t j ∨ ForcedComplete e s j) := by
  decide +kernel

/-- Every first vertex of a tail misses both near bags. -/
theorem IsVVertex.miss_near {t : Fin 7} {v : V} (hv : H.IsVVertex t v)
    (w : H.carrier) (hw : H.bag w = t - 1 ∨ H.bag w = t + 1) : ¬G.Adj v w := by
  obtain ⟨z, p, hp⟩ := hv
  simpa only [SimpleGraph.Walk.getVert_zero] using hp.miss_near 0 (Nat.zero_le _) w hw

theorem IsVVertex.outside {t : Fin 7} {v : V} (hv : H.IsVVertex t v) : v ∉ H.carrier := by
  obtain ⟨z, p, hp⟩ := hv
  exact hp.first_outside

theorem IsVVertex.meets_opposites {t : Fin 7} {v : V} (hv : H.IsVVertex t v) :
    H.MeetsBag v (t - 3) ∧ H.MeetsBag v (t + 3) := by
  obtain ⟨z, p, hp⟩ := hv
  exact ⟨hp.first_minus, hp.first_plus⟩

/-- Lemma n7.5, with the exact preceding confinement and near-bag exclusion
conclusions made explicit. No parity or completeness conclusion is assumed. -/
theorem IsVVertex.central_paths_odd_complete
    {X : Set V} {t : Fin 7} {v : V} (hv : H.IsVVertex t v)
    (hG : OddHoleFree G) (hXout : X ⊆ H.carrierᶜ) (r : Fin 7)
    (hconf : ∀ w : H.carrier, (∃ x ∈ X, G.Adj x w) → ThreeConsecutive r (H.bag w))
    (hmiss : ∀ x ∈ X, ∀ w : H.carrier,
      (H.bag w = t - 1 ∨ H.bag w = t + 1) → ¬G.Adj x w)
    (w : H.carrier) (hw : H.bag w = t) (hwX : ∃ x ∈ X, G.Adj x w)
    (p : G.Walk w.val v) (hp : InducedWalk p) (hpX : InteriorIn p X) :
    Odd p.length ∧ ∀ a : H.carrier,
      (H.bag a = t - 2 ∨ H.bag a = t - 1 ∨
        H.bag a = t + 1 ∨ H.bag a = t + 2) → G.Adj w a := by
  have hrt : ThreeConsecutive r t := by simpa only [hw] using hconf w hwX
  have hno (a : H.carrier) (haw : H.bag a ≠ H.bag w) : a.val ∉ p.support :=
    not_mem_support_of_interior_in hXout p hpX a.property
      (fun hh => haw (congrArg H.bag (Subtype.ext hh)))
      (fun hh => hv.outside (hh ▸ a.property))
  have hmnear (a : H.carrier) (ha : H.bag a = t - 1 ∨ H.bag a = t + 1) :
      ∀ k, 0 < k → k < p.length → ¬G.Adj a.val (p.getVert k) := by
    intro k hk0 hkl hh
    exact hmiss _ (hpX k hk0 hkl) a ha hh.symm
  have hmopp (a : H.carrier) (ha : H.bag a = t - 3 ∨ H.bag a = t + 3) :
      ∀ k, 0 < k → k < p.length → ¬G.Adj a.val (p.getVert k) := by
    intro k hk0 hkl hh
    exact confined_central_misses_opposite r t (H.bag a) hrt ha
      (hconf a ⟨p.getVert k, hpX k hk0 hkl, hh.symm⟩)
  have hodd : Odd p.length := by
    obtain ⟨a, ha, hva⟩ := hv.meets_opposites.1
    have hwaO : HeptaOpposite (H.bag w) (H.bag a) := by
      rw [hw, ha]; fin_cases t <;> decide
    obtain ⟨c, hc, hwc, hac⟩ := H.axioms.common_neighbor_of_opposite w a (t - 1) hwaO
      (by rw [hw]; fin_cases t <;> decide)
      (by rw [ha]; fin_cases t <;> decide)
    exact hG.odd_of_external_three_edge_closure p hp c a
      (hno c (by rw [hc, hw]; fin_cases t <;> decide))
      (hno a (by rw [ha, hw]; fin_cases t <;> decide))
      hwc hac.symm hva.symm (H.axioms.nonadjacent_of_opposite w a hwaO)
      (fun hh => hv.miss_near c (Or.inl hc) hh.symm)
      (hmnear c (Or.inl hc)) (hmopp a (Or.inl ha))
  have hnear : ∀ a : H.carrier,
      (H.bag a = t - 1 ∨ H.bag a = t + 1) → G.Adj w a := by
    intro a ha
    by_contra hwa
    obtain ⟨s, k, hs, hk, hcase, hak, hsk, hforced⟩ := central_closure_indices t (H.bag a) ha
    have hvs : H.MeetsBag v s := by
      rcases hs with hs | hs
      · simpa only [hs] using hv.meets_opposites.1
      · simpa only [hs] using hv.meets_opposites.2
    obtain ⟨n, hn, hvn⟩ := hvs
    obtain ⟨c, hc, hac⟩ := (H.axioms.linked_of_near (H.bag a) k hak).1 a rfl
    have hwc : G.Adj w c := by
      by_contra hwc
      rcases hcase with ⟨ham, hkp⟩ | ⟨hkm, hap⟩
      · exact H.axioms.miss_triangle (t - 1) a w c ham (by rw [hw]; ring)
          (by rw [hc, hkp]; ring) (fun hh => hwa hh.symm) hwc hac
      · exact H.axioms.miss_triangle (t - 1) c w a (hc.trans hkm) (by rw [hw]; ring)
          (by rw [hap]; ring) (fun hh => hwc hh.symm) hwa hac.symm
    have hnot : ¬BagsComplete (G.induce H.carrier) H.bag t (H.bag a) :=
      fun hh => hwa (hh w a hw rfl)
    have hna : G.Adj n a :=
      H.axioms.complete_transfer t (H.bag a) s (H.bag a) hnot hforced n a hn rfl
    have hcn : ¬G.Adj c n := H.axioms.nonadjacent_of_opposite c n (by
      simpa only [hc, hn] using hsk.symm)
    have hnw : ¬G.Adj n w := H.axioms.nonadjacent_of_opposite n w (by
      rw [hn, hw]
      rcases hs with hs | hs <;> rw [hs] <;> fin_cases t <;> decide)
    have hcnear : H.bag c = t - 1 ∨ H.bag c = t + 1 := by simpa only [hc] using hk
    have hnopp : H.bag n = t - 3 ∨ H.bag n = t + 3 := by simpa only [hn] using hs
    have heven := hG.even_of_external_four_edge_closure p hp c a n
      (hno c (by rw [hc, hw]; rcases hk with hk | hk <;> rw [hk] <;> fin_cases t <;> decide))
      (hno a (by rw [hw]; rcases ha with ha | ha <;> rw [ha] <;> fin_cases t <;> decide))
      (hno n (by rw [hn, hw]; rcases hs with hs | hs <;> rw [hs] <;> fin_cases t <;> decide))
      hwc hac.symm hna.symm hvn.symm
      (fun hh => hv.miss_near c hcnear hh.symm) hcn (fun hh => hwa hh.symm)
      (fun hh => hv.miss_near a ha hh.symm) hnw
      (hmnear c hcnear) (hmnear a ha) (hmopp n hnopp)
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  refine ⟨hodd, ?_⟩
  intro a ha
  rcases ha with ha | ha | ha | ha
  · obtain ⟨c, hc, hac⟩ := (H.axioms.linked_consecutive (t - 2)).1 a ha
    have hc' : H.bag c = t - 1 := by convert hc using 1 <;> ring
    exact (H.axioms.close_triangle (t - 2) a c w ha hc (by rw [hw]; ring)
      hac (hnear c (Or.inl hc')).symm).symm
  · exact hnear a (Or.inl ha)
  · exact hnear a (Or.inr ha)
  · obtain ⟨c, hc, hca⟩ := (H.axioms.linked_consecutive (t + 1)).2 a (by rw [ha]; ring)
    exact H.axioms.close_triangle t w c a hw hc ha (hnear c (Or.inr hc)) hca

/-- Lemma n7.5 for an actual connected non-V region, using only the exact
two earlier path-lemma interfaces. -/
theorem central_paths_odd_complete_of_path_lemmas (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction)
    {X : Set V} (hX : (G.induce X).Connected)
    (hXV : ∀ x ∈ X, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧
      ∀ j, ¬H.IsVVertex j x)
    {t : Fin 7} {v : V} (hv : H.IsVVertex t v) (hvX : ∃ x ∈ X, G.Adj v x)
    (w : H.carrier) (hw : H.bag w = t) (hwX : ∃ x ∈ X, G.Adj x w)
    (p : G.Walk w.val v) (hp : InducedWalk p) (hpX : InteriorIn p X) :
    Odd p.length ∧ ∀ a : H.carrier,
      (H.bag a = t - 2 ∨ H.bag a = t - 1 ∨
        H.bag a = t + 1 ∨ H.bag a = t + 2) → G.Adj w a := by
  obtain ⟨r, hr⟩ := hconf X hX hXV
  exact hv.central_paths_odd_complete hG (fun x hx => (hXV x hx).1) r hr
    (H.nonV_region_misses_near hblock hX hXV hv hvX) w hw hwX p hp hpX

end HeptagramBagSystem
end TwoP3
