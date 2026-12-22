import TwoP3Formal.LocalBoundaryParity

/-! Extending same-part path parity across the central boundary bags. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- If an added interior vertex either sees both ends or forces such a
common neighbor on the preceding path segment, even parity is preserved. -/
theorem even_path_of_central_extensions {D C : Set V} {a b : V}
    (hD : ∀ p : G.Walk a b, InducedWalk p → InteriorIn p D → Even p.length)
    (hC : ∀ x ∈ C, (G.Adj a x ∧ G.Adj b x) ∨
      (∀ p : G.Walk a x, InducedWalk p → InteriorIn p D →
        ∃ z ∈ p.support, G.Adj a z ∧ G.Adj b z))
    (q : G.Walk a b) (hq : InducedWalk q) (hqDC : InteriorIn q (D ∪ C)) : Even q.length := by
  classical
  by_cases hqD : InteriorIn q D
  · exact hD q hq hqD
  have hex : ∃ k, 0 < k ∧ k < q.length ∧ q.getVert k ∈ C := by
    by_contra hn
    apply hqD
    intro k hk0 hkl
    exact (hqDC k hk0 hkl).resolve_right (fun hc => hn ⟨k, hk0, hkl, hc⟩)
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hk0 : 0 < k := hk.1
  have hkl : k < q.length := hk.2.1
  have hkC : q.getVert k ∈ C := hk.2.2
  have hprefix : InteriorIn (q.take k) D := by
    intro j hj0 hjl
    have hjk : j < k := by rw [walk_length_take] at hjl; omega
    have hjq : j < q.length := by omega
    have hnC : q.getVert j ∉ C := by
      intro hjC
      have hh := Nat.find_min' hex ⟨hj0, hjq, hjC⟩
      change k ≤ j at hh
      omega
    rw [walk_getVert_take q k j hjk.le]
    exact (hqDC j hj0 hjq).resolve_right hnC
  rcases hC (q.getVert k) hkC with ⟨hak, hbk⟩ | hc
  · rw [hq.length_two_of_common_in_support (q.getVert_mem_support k) hak hbk]
    decide
  · obtain ⟨z, hz, haz, hbz⟩ := hc (q.take k) (hq.take k) hprefix
    have hzq : z ∈ q.support := by
      obtain ⟨j, hjz, hjl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
      have hjk : j ≤ k := by rw [walk_length_take] at hjl; omega
      rw [walk_getVert_take q k j hjk] at hjz
      exact hjz ▸ q.getVert_mem_support j
    rw [hq.length_two_of_common_in_support hzq haz hbz]
    decide

namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

/-- The component path-meeting theorem produces the common neighbor needed
by the central-extension parity argument. -/
theorem OppositeBoundaryPathHits.common_neighbor_on_core_path {D : Set V} {t : Fin 7}
    (hhit : H.OppositeBoundaryPathHits D t)
    (hfull : ∀ v ∈ D, H.IsVVertex t v → ∀ w : H.carrier,
      (H.bag w = t - 3 ∨ H.bag w = t + 3) → (∃ x ∈ D, G.Adj x w) → G.Adj v w)
    (a b x : H.carrier) (ha : H.bag a = t - 3 ∨ H.bag a = t + 3)
    (hb : H.bag b = t - 3 ∨ H.bag b = t + 3) (hx : H.bag x = t)
    (haD : ∃ z ∈ D, G.Adj z a) (hbD : ∃ z ∈ D, G.Adj z b) (hxD : ∃ z ∈ D, G.Adj z x)
    (p : G.Walk a.val x.val) (hp : InducedWalk p) (hpD : InteriorIn p D) :
    ∃ z ∈ p.support, G.Adj a.val z ∧ G.Adj b.val z := by
  have hrD : InteriorIn p.reverse D := by
    intro k hk0 hkl
    simp only [SimpleGraph.Walk.length_reverse] at hkl
    rw [SimpleGraph.Walk.getVert_reverse]
    exact hpD (p.length - k) (by omega) (by omega)
  obtain ⟨k, hk0, hkl, hkt⟩ := hhit x a hx hxD ha haD p.reverse hp.reverse hrD
  refine ⟨p.reverse.getVert k, ?_, (hfull _ (hrD k hk0 hkl) hkt a ha haD).symm,
    (hfull _ (hrD k hk0 hkl) hkt b hb hbD).symm⟩
  simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using p.reverse.getVert_mem_support k

end HeptagramBagSystem
end TwoP3
