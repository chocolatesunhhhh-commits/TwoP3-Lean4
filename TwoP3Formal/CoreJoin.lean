import TwoP3Formal.Multipartite
import TwoP3Formal.HeptagramNormalization
import TwoP3Formal.StructuralConsequences

/-! Construct the structural join from an actual core and its complete
complement. The multipartite property follows from forbidden subgraphs. -/
namespace TwoP3
open SimpleGraph

noncomputable def joinInducedComplIso {V : Type*} (G : SimpleGraph V) (W : Set V)
    (hcomplete : ∀ u ∈ W, ∀ v ∉ W, G.Adj u v) :
    join (G.induce W) (G.induce Wᶜ) ≃g G := by
  classical
  refine { toEquiv := Equiv.Set.sumCompl W, map_rel_iff' := ?_ }
  rintro (u | u) (v | v)
  · rfl
  · exact iff_true_intro (hcomplete u u.property v v.property)
  · exact iff_true_intro (hcomplete v v.property u u.property).symm
  · rfl

def joinIso {V W V' W' : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {G' : SimpleGraph V'} {H' : SimpleGraph W'}
    (f : G ≃g G') (g : H ≃g H') : join G H ≃g join G' H' where
  toEquiv := Equiv.sumCongr f.toEquiv g.toEquiv
  map_rel_iff' := by
    rintro (u | u) (v | v)
    · exact f.map_rel_iff
    · rfl
    · rfl
    · exact g.map_rel_iff

noncomputable def coreJoinCertificate_of_cover
    (G : FinGraph) (W : Set (Fin G.order))
    (hfree : ¬Nonempty (forbidden ↪g G.graph))
    (hcomplete : ∀ u ∈ W, ∀ v ∉ W, G.graph.Adj u v)
    (hchi : (G.graph.induce W).chromaticNumber = 4)
    (homega : (G.graph.induce W).cliqueNum = 3)
    (e : antiC7 ↪g G.graph.induce W) : CoreJoinCertificate G := by
  classical
  let H := FinGraph.ofFintype (G.graph.induce W)
  let K := FinGraph.ofFintype (G.graph.induce Wᶜ)
  let eh := FinGraph.ofFintypeIso (G.graph.induce W)
  let ek := FinGraph.ofFintypeIso (G.graph.induce Wᶜ)
  let ep : antiC7 ↪g G.graph := (SimpleGraph.Embedding.induce W).comp e
  let p := multipartite_of_complete_to_antiC7 hfree ep Wᶜ
    (fun v hv i => (hcomplete (e i) (e i).property v hv).symm)
  refine {
    core := H
    factor := K
    parts := p.parts
    bag := fun v => p.bag (ek.symm v)
    bag_surjective := p.bag_surjective.comp ek.symm.surjective
    factor_eq := ?_
    core_chi := ?_
    core_omega := ?_
    core_antihole := eh.toEmbedding.comp e
    iso := (joinInducedComplIso G.graph W hcomplete).symm.trans (joinIso eh ek) }
  · ext i j
    change K.graph.Adj i j ↔ (⊤ : SimpleGraph (Fin p.parts)).Adj
      (p.bag (ek.symm i)) (p.bag (ek.symm j))
    rw [← ek.symm.map_rel_iff]
    change (G.graph.induce Wᶜ).Adj (ek.symm i) (ek.symm j) ↔ _
    exact iff_of_eq (congrArg
      (fun J : SimpleGraph ↥(Wᶜ) => J.Adj (ek.symm i) (ek.symm j)) p.graph_eq)
  · change (FinGraph.ofFintype (G.graph.induce W)).chi = 4
    rw [FinGraph.chi_ofFintype, hchi]
    rfl
  · have hc : H.graph.cliqueNum = (G.graph.induce W).cliqueNum :=
      le_antisymm (cliqueNum_le_of_hom eh.symm.toEmbedding.toHom)
        (cliqueNum_le_of_hom eh.toEmbedding.toHom)
    exact hc.trans homega

noncomputable def coreJoinCertificate_of_heptagram
    (G : FinGraph) (W : Set (Fin G.order))
    (hfree : ¬Nonempty (forbidden ↪g G.graph))
    (hcomplete : ∀ u ∈ W, ∀ v ∉ W, G.graph.Adj u v)
    (b : W → Fin 7) (h : FullHeptagram (G.graph.induce W) b) :
    CoreJoinCertificate G :=
  coreJoinCertificate_of_cover G W hfree hcomplete
    h.chromatic_number h.clique_number h.antiC7Embedding

end TwoP3
