import TwoP3Formal.LocalExtension
import TwoP3Formal.CutsetParity

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Ambient path conditions through a component become exactly the local
Kempe conditions after restricting to the component and its boundary. -/
theorem boundaryPartData_of_region (D U S A P : Set V)
    (hSU : S ⊆ U) (hAU : A ⊆ U) (hSA : Disjoint S A)
    (hrest : ∀ x ∈ S, ∀ y ∈ U, y ∉ S ∪ A → G.Adj x y)
    (heven : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ p : G.Walk u v,
      InducedWalk p → InteriorIn p D → Even p.length)
    (hblocked : ∀ ⦃u v : V⦄, u ∈ S → v ∈ A → ∀ p : G.Walk u v,
      InducedWalk p → InteriorIn p D →
        Even p.length ∧ ∃ k, k ≤ p.length ∧ p.getVert k ∈ P)
    (hcomplete : ∀ p ∈ P, ∀ a ∈ A, G.Adj p a) :
    BoundaryPartData (G.induce (D ∪ U))
      (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' P) := by
  have interior {u v : ↥(D ∪ U)} (p : (G.induce (D ∪ U)).Walk u v)
      (hp : InteriorOutside p (Subtype.val ⁻¹' U)) :
      InteriorIn (p.map (SimpleGraph.Embedding.induce (D ∪ U)).toHom) D := by
    intro k hk0 hkl
    have hkl' : k < p.length := by simpa using hkl
    have hn : (p.getVert k).val ∉ U := hp k hk0 hkl'
    have hd : (p.getVert k).val ∈ D := (p.getVert k).property.resolve_right hn
    simpa using hd
  refine ⟨fun _ h => hSU h, fun _ h => hAU h, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr (fun _ hs ha => Set.disjoint_left.mp hSA hs ha)
  · intro x hx y hy hn
    exact hrest x hx y hy hn
  · intro u v hu hv p hp hout
    have hh := heven hu hv (p.map (SimpleGraph.Embedding.induce (D ∪ U)).toHom)
      (hp.map (SimpleGraph.Embedding.induce (D ∪ U))) (interior p hout)
    simpa using hh
  · intro u v hu hv p hp hout
    have hh := hblocked hu hv (p.map (SimpleGraph.Embedding.induce (D ∪ U)).toHom)
      (hp.map (SimpleGraph.Embedding.induce (D ∪ U))) (interior p hout)
    simpa using hh
  · intro p hp a ha
    exact hcomplete p hp a ha

end TwoP3
