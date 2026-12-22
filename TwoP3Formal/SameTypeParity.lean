import TwoP3Formal.VTwoStepParity
import TwoP3Formal.PathParityAssembly

/-! Parity of paths between V-vertices of the same type. -/
namespace TwoP3
open SimpleGraph FullHeptagram
variable {V : Type*} {G : SimpleGraph V}

namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

theorem IsVVertex.opposite_adj_iff {t : Fin 7} {v : V} (hv : H.IsVVertex t v)
    (a b : H.carrier) (ha : H.bag a = t - 3) (hb : H.bag b = t + 3)
    (hab : G.Adj a b) : G.Adj v a ↔ G.Adj v b := by
  obtain ⟨z, p, hp⟩ := hv
  constructor
  · intro hva
    by_contra hvb
    exact hp.minus_misses_plus a b ha hva hb hvb hab
  · intro hvb
    by_contra hva
    exact hp.plus_misses_minus b a hb hvb ha hva hab.symm

private theorem opposite_or_minus_complete : ∀ t e : Fin 7,
    ForcedComplete e (t - 3) (t + 3) ∨ ForcedComplete e (t - 1) (t - 3) := by
  decide +kernel

/-- A same-type pair with no common neighbor in one opposite bag has an
external induced four-edge path through that bag and a near bag. -/
theorem same_type_four_edge_closure {t : Fin 7} {u v : V}
    (hu : H.IsVVertex t u) (hv : H.IsVVertex t v)
    (hn : ¬∃ a : H.carrier, H.bag a = t - 3 ∧ G.Adj u a ∧ G.Adj v a) :
    ∃ a c b : H.carrier, H.bag a = t - 3 ∧ H.bag c = t - 1 ∧ H.bag b = t - 3 ∧
      G.Adj u a ∧ G.Adj a c ∧ G.Adj c b ∧ G.Adj b v ∧
      ¬G.Adj a v ∧ ¬G.Adj a b ∧ ¬G.Adj c u ∧ ¬G.Adj c v ∧ ¬G.Adj b u := by
  obtain ⟨a, ha, hua⟩ := hu.meets_opposites.1
  obtain ⟨b, hb, hvb⟩ := hv.meets_opposites.1
  obtain ⟨d, hd, hvd⟩ := hv.meets_opposites.2
  have hud : ¬G.Adj u d := by
    intro hud
    obtain ⟨z, hz, hdz⟩ := (H.axioms.linked_consecutive (t + 3)).1 d hd
    have hz' : H.bag z = t - 3 := by
      convert hz using 1 <;> fin_cases t <;> decide
    exact hn ⟨z, hz', (hu.opposite_adj_iff z d hz' hd hdz.symm).mpr hud,
      (hv.opposite_adj_iff z d hz' hd hdz.symm).mpr hvd⟩
  have hnot : ¬BagsComplete (G.induce H.carrier) H.bag (t - 3) (t + 3) := by
    intro hh
    exact hud ((hu.opposite_adj_iff a d ha hd (hh a d ha hd)).mp hua)
  have hcomp := H.axioms.complete_transfer (t - 3) (t + 3) (t - 1) (t - 3)
    hnot (opposite_or_minus_complete t)
  obtain ⟨c, hc⟩ := H.axioms.bag_surjective (t - 1)
  exact ⟨a, c, b, ha, hc, hb, hua, (hcomp c a hc ha).symm, hcomp c b hc hb, hvb.symm,
    (fun hh => hn ⟨a, ha, hua, hh.symm⟩), H.axioms.same_bag_nonadjacent a b (ha.trans hb.symm),
    (fun hh => hu.miss_near c (Or.inl hc) hh.symm),
    (fun hh => hv.miss_near c (Or.inl hc) hh.symm),
    (fun hh => hn ⟨b, hb, hh.symm, hvb⟩)⟩

/-- If one opposite bag and the corresponding near bag miss the interior,
the parity between nonadjacent same-type vertices is forced to be even. -/
theorem same_type_paths_even_of_missing_bags {t : Fin 7} {u v : V}
    (hu : H.IsVVertex t u) (hv : H.IsVVertex t v) (hG : OddHoleFree G)
    (p : G.Walk u v) (hp : InducedWalk p) (hnadj : ¬G.Adj u v)
    (hout : ∀ k, k ≤ p.length → p.getVert k ∉ H.carrier)
    (hmiss : ∀ k, 0 < k → k < p.length → ∀ a : H.carrier,
      (H.bag a = t - 3 ∨ H.bag a = t - 1) → ¬G.Adj (p.getVert k) a) :
    Even p.length := by
  have hno (a : H.carrier) : a.val ∉ p.support := by
    intro ha
    obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha
    exact hout k hkl (hk.symm ▸ a.property)
  by_cases hc : ∃ a : H.carrier, H.bag a = t - 3 ∧ G.Adj u a ∧ G.Adj v a
  · obtain ⟨a, ha, hua, hva⟩ := hc
    exact hG.even_of_external_common_neighbor p hp hnadj a (hno a) hua.symm hva.symm
      (fun k hk0 hkl hh => hmiss k hk0 hkl a (Or.inl ha) hh.symm)
  · obtain ⟨a, c, b, ha, hc, hb, hua, hac, hcb, hbv, hav, hab, hcu, hcv, hbu⟩ :=
      same_type_four_edge_closure hu hv hc
    exact hG.even_of_external_four_edge_closure p hp a c b (hno a) (hno c) (hno b)
      hua hac hcb hbv hav hab hcu hcv hbu
      (fun k hk0 hkl hh => hmiss k hk0 hkl a (Or.inl ha) hh.symm)
      (fun k hk0 hkl hh => hmiss k hk0 hkl c (Or.inr hc) hh.symm)
      (fun k hk0 hkl hh => hmiss k hk0 hkl b (Or.inl hb) hh.symm)

/-- The path form of n7.5, avoiding any need to choose an ambient component
for the internal vertices of the particular path. -/
theorem central_paths_odd_of_internal_nonV (H : HeptagramBagSystem G)
    (hG : OddHoleFree G) (hconf : NoVConfinement H) (hblock : H.NonVNearPathObstruction)
    {t : Fin 7} {v : V} (hv : H.IsVVertex t v) (w : H.carrier) (hw : H.bag w = t)
    (p : G.Walk w.val v) (hp : InducedWalk p)
    (hint : ∀ k, 0 < k → k < p.length → p.getVert k ∉ H.carrier ∧
      ¬H.IsCompleteVertex (p.getVert k) ∧ ∀ j, ¬H.IsVVertex j (p.getVert k)) :
    Odd p.length := by
  have hp0 : 0 < p.length := by
    by_contra hp0
    have heq := p.eq_of_length_eq_zero (by omega)
    exact hv.outside (heq ▸ w.property)
  by_cases hp1 : p.length = 1
  · simp [hp1]
  have hn : 2 ≤ p.length := by omega
  let X := pathInterior p
  have hX : (G.induce X).Connected := pathInterior_connected p hn
  have hXV : ∀ x ∈ X, x ∉ H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀ j, ¬H.IsVVertex j x := by
    rintro x ⟨k, hk0, hkl, rfl⟩
    exact hint k hk0 hkl
  have hwX : ∃ x ∈ X, G.Adj x w := by
    refine ⟨p.getVert 1, ⟨1, by omega, by omega, rfl⟩, ?_⟩
    simpa only [SimpleGraph.Walk.getVert_zero] using (p.adj_getVert_succ (i := 0) hp0).symm
  have hvX : ∃ x ∈ X, G.Adj v x := by
    refine ⟨p.getVert (p.length - 1), ⟨p.length - 1, by omega, by omega, rfl⟩, ?_⟩
    have hh := (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
    simpa only [show p.length - 1 + 1 = p.length by omega,
      SimpleGraph.Walk.getVert_length] using hh
  exact (H.central_paths_odd_complete_of_path_lemmas hG hconf hblock hX hXV hv hvX
    w hw hwX p hp (fun k hk0 hkl => ⟨k, hk0, hkl, rfl⟩)).1

end HeptagramBagSystem
end TwoP3
