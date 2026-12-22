import TwoP3Formal.LocalBoundaryGeometry
import TwoP3Formal.CentralBoundaryParity
import TwoP3Formal.FixedCoreColoring
import TwoP3Formal.ComponentOppositeParity

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

def localOppositeBoundary (H : HeptagramBagSystem G) (D : Set V) (t : Fin 7) : Set V :=
  boundaryCorePart (G := G) H.bag D (t - 3) ∪ boundaryCorePart (G := G) H.bag D (t + 3)

theorem mem_localOppositeBoundary {D : Set V} {t : Fin 7} {v : V} :
    v ∈ H.localOppositeBoundary D t ↔ ∃ hv : v ∈ H.carrier,
      v ∈ externalNeighborhood G D ∧
        (H.bag ⟨v,hv⟩ = t - 3 ∨ H.bag ⟨v,hv⟩ = t + 3) := by
  constructor
  · rintro (⟨hv,hvN,hb⟩ | ⟨hv,hvN,hb⟩)
    · exact ⟨hv,hvN,Or.inl hb⟩
    · exact ⟨hv,hvN,Or.inr hb⟩
  · rintro ⟨hv,hvN,hb | hb⟩
    · exact Or.inl ⟨hv,hvN,hb⟩
    · exact Or.inr ⟨hv,hvN,hb⟩

private theorem other_bag_near : ∀ t i : Fin 7,
    i ≠ t → i ≠ t - 3 → i ≠ t + 3 →
      i = t - 2 ∨ i = t - 1 ∨ i = t + 1 ∨ i = t + 2 := by decide +kernel

private theorem local_missing_side : ∀ (two : Bool) (t : Fin 7),
    LocalActiveType two t → ∃ f : Fin 7,
      (f = 3 ∨ f = 6) ∧ (f = t - 2 ∨ f = t + 2) := by
  unfold LocalActiveType
  decide +kernel

private theorem two_step_ne : ∀ t f : Fin 7, (f = t - 2 ∨ f = t + 2) → f ≠ t := by decide

/-- The exact local Kempe data for an active central bag. Every field is
derived from the proved component geometry and the missing core bags. -/
theorem LocalBoundaryGeometry.boundaryPartData {D : Set V} {two : Bool}
    (geo : LocalBoundaryGeometry H D two) (hG : OddHoleFree G)
    (hDW : D ⊆ H.carrierᶜ)
    (hN : externalNeighborhood G D ⊆ H.coloringCore)
    (t : Fin 7) (ht : LocalActiveType two t) :
    BoundaryPartData (G.induce (localComponentPiece G D))
      (Subtype.val ⁻¹' externalNeighborhood G D)
      (Subtype.val ⁻¹' boundaryCorePart (G := G) H.bag D t)
      (Subtype.val ⁻¹' H.localOppositeBoundary D t)
      (Subtype.val ⁻¹' {v | v ∈ D ∧ H.IsVVertex t v}) := by
  obtain ⟨f, hfmiss, hf⟩ := local_missing_side two t ht
  have hmissing (w : H.carrier) (hw : H.bag w = f) :
      ∀ x ∈ D, ¬G.Adj x w := by
    intro x hx hxw
    apply H.normalized_boundary_missing D two geo.support w ?_ x hx hxw.symm
    rcases hfmiss with hh | hh
    · exact Or.inl (hw.trans hh)
    · exact Or.inr (Or.inl (hw.trans hh))
  have hcentral (a : H.carrier) (ha : H.bag a = t) (haD : ∃ x ∈ D, G.Adj x a)
      (w : H.carrier) (hw : H.bag w = f) : G.Adj a w := by
    apply geo.central_complete t ht a ha haD w
    rcases hf with hf | hf
    · exact Or.inl (hw.trans hf)
    · exact Or.inr (Or.inr (Or.inr (hw.trans hf)))
  apply boundaryPartData_of_region D (externalNeighborhood G D)
    (boundaryCorePart (G := G) H.bag D t) (H.localOppositeBoundary D t)
    {v | v ∈ D ∧ H.IsVVertex t v}
  · intro v hv
    exact hv.choose_spec.1
  · intro v hv
    exact (mem_localOppositeBoundary.mp hv).choose_spec.1
  · apply Set.disjoint_left.mpr
    intro v hvS hvA
    obtain ⟨hv,_,hb⟩ := hvS
    obtain ⟨hv',_,hbo⟩ := mem_localOppositeBoundary.mp hvA
    have hnot : ∀ t : Fin 7, ¬(t = t - 3 ∨ t = t + 3) := by decide
    exact hnot t (hb ▸ hbo)
  · intro x hx y hy hrest
    obtain ⟨hxW,hxN,hxt⟩ := hx
    have hxD := H.boundaryCorePart_neighbor ⟨hxW,hxN,hxt⟩
    rcases hN hy with hyW | hyK
    · apply geo.central_complete t ht ⟨x,hxW⟩ hxt hxD ⟨y,hyW⟩
      apply other_bag_near t (H.bag ⟨y,hyW⟩)
      · exact fun he => hrest (Or.inl ⟨hyW,hy,he⟩)
      · exact fun he => hrest (Or.inr (Or.inl ⟨hyW,hy,he⟩))
      · exact fun he => hrest (Or.inr (Or.inr ⟨hyW,hy,he⟩))
    · exact (hyK ⟨x,hxW⟩).symm
  · intro u v hu hv p hp hpD
    obtain ⟨huW,huN,hu⟩ := hu
    obtain ⟨hvW,hvN,hv⟩ := hv
    exact central_boundary_paths_even_of_complete_missing hG D hDW t f
      (two_step_ne t f hf) hmissing hcentral ⟨u,huW⟩ ⟨v,hvW⟩ hu hv
      (H.boundaryCorePart_neighbor ⟨huW,huN,hu⟩)
      (H.boundaryCorePart_neighbor ⟨hvW,hvN,hv⟩) p hp hpD
  · intro u v hu hv p hp hpD
    obtain ⟨huW,huN,hu⟩ := hu
    obtain ⟨hvW,hvN,hv⟩ := mem_localOppositeBoundary.mp hv
    have huD := H.boundaryCorePart_neighbor ⟨huW,huN,hu⟩
    have hvD : ∃ x ∈ D, G.Adj x v := by
      obtain ⟨x,hx,hvx⟩ := hvN.2
      exact ⟨x,hx,hvx.symm⟩
    refine ⟨central_opposite_path_even_of_missing hG D hDW t ⟨u,huW⟩ ⟨v,hvW⟩
      hu hv f (hf.elim Or.inl (fun hh => Or.inr (Or.inl hh)))
      (fun x hx w hw => hmissing w hw x hx) p hp hpD, ?_⟩
    obtain ⟨k,hk0,hkl,hk⟩ := geo.hits t ht ⟨u,huW⟩ ⟨v,hvW⟩ hu huD hv hvD p hp hpD
    exact ⟨k,hkl.le,hpD k hk0 hkl,hk⟩
  · intro v hv a ha
    obtain ⟨haW,haN,ha⟩ := mem_localOppositeBoundary.mp ha
    apply geo.opposite_complete t ht v hv.1 hv.2 ⟨a,haW⟩ ha
    obtain ⟨x,hx,hax⟩ := haN.2
    exact ⟨x,hx,hax.symm⟩

end HeptagramBagSystem
end TwoP3
