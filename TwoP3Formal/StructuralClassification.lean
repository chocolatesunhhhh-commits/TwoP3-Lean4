import TwoP3Formal.StructuralAssembly

/-! The full structural conclusion retains the actual basic class, rather
than only the numerical core certificate needed for the main coloring result. -/
namespace TwoP3
open SimpleGraph

/-- The core is exactly a seven-bag heptagram or an eleven-bag T11 blowup. -/
def BasicCoreClass {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃b : V → Fin 7, FullHeptagram G b) ∨
  (∃b : V → Fin 11, Function.Surjective b ∧ G = T11Blowup b)

structure StructuralDecomposition (F : FinGraph) where
  carrier : Set (Fin F.order)
  core_class : BasicCoreClass (F.graph.induce carrier)
  complete : ∀u∈carrier, ∀v∉carrier, F.graph.Adj u v
  factor : MultipartitePresentation (F.graph.induce carrierᶜ)
  parts_eq : factor.parts = F.omega - 3

/-- This is an actual isomorphism to the complete join described by Theorem 1.4. -/
noncomputable def StructuralDecomposition.joinIso {F : FinGraph}
    (s : StructuralDecomposition F) :
    F.graph ≃g join (F.graph.induce s.carrier) (F.graph.induce s.carrierᶜ) :=
  (joinInducedComplIso F.graph s.carrier s.complete).symm

theorem BasicCoreClass.numbers {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : BasicCoreClass G) :
    G.chromaticNumber=4 ∧ G.cliqueNum=3 ∧ Nonempty (antiC7 ↪g G) := by
  rcases h with ⟨b,hb⟩ | ⟨b,hb,rfl⟩
  · exact ⟨hb.chromatic_number,hb.clique_number,⟨hb.antiC7Embedding⟩⟩
  · exact ⟨T11Blowup_chromatic_number b hb,T11Blowup_clique_number b hb,
      ⟨antiC7EmbeddingT11Blowup b hb⟩⟩

noncomputable def structuralDecomposition_of_cover
    (F : FinGraph) (W : Set (Fin F.order))
    (hfree : ¬Nonempty (forbidden ↪g F.graph))
    (hclass : BasicCoreClass (F.graph.induce W))
    (hcomplete : ∀u∈W, ∀v∉W, F.graph.Adj u v) : StructuralDecomposition F := by
  classical
  let nums := hclass.numbers
  let e := nums.2.2.some
  let p := multipartite_of_complete_to_antiC7 hfree
    ((SimpleGraph.Embedding.induce W).comp e) Wᶜ
    (fun v hv i => (hcomplete (e i) (e i).property v hv).symm)
  have hk : (F.graph.induce Wᶜ).cliqueNum=p.parts := by
    calc
      (F.graph.induce Wᶜ).cliqueNum =
          ((⊤ : SimpleGraph (Fin p.parts)).comap p.bag).cliqueNum :=
        congrArg SimpleGraph.cliqueNum p.graph_eq
      _ = (⊤ : SimpleGraph (Fin p.parts)).cliqueNum :=
        cliqueNum_comap_surjective _ p.bag p.bag_surjective
      _ = p.parts := by simp [cliqueNum_top]
  let iso := joinInducedComplIso F.graph W hcomplete
  have hg : F.graph.cliqueNum=(join (F.graph.induce W) (F.graph.induce Wᶜ)).cliqueNum :=
    Nat.le_antisymm (cliqueNum_le_of_hom iso.symm.toEmbedding.toHom)
      (cliqueNum_le_of_hom iso.toEmbedding.toHom)
  rw [cliqueNum_join,nums.2.1,hk] at hg
  exact ⟨W,hclass,hcomplete,p,by change p.parts=F.graph.cliqueNum-3; omega⟩

/-- Exact strengthened structural theorem, including the number of factor parts. -/
def Theorem14 : Prop :=
  ∀F : FinGraph, Admissible F.graph → Nonempty (antiC7 ↪g F.graph) →
    ¬Nonempty (CompliantSeparation F) → Nonempty (StructuralDecomposition F)

/-- The full basic-class statement follows from the attachment cutset lemma. -/
theorem theorem14_of_heptagram_attachment (hattach : HeptagramAttachmentCutset) :
    Theorem14 := by
  classical
  intro F hF h7 hcut
  by_cases hT : Nonempty (T11 ↪g F.graph)
  · obtain ⟨e⟩ := hT
    obtain ⟨S,hmax⟩ := (T11BagSystem.of_embedding e).exists_maximal
    have hcover := S.covers_of_no_compliant F hF hmax hcut
    have hclass : BasicCoreClass (F.graph.induce S.carrier) := by
      right
      refine ⟨S.bag,S.surjective,?_⟩
      ext a b
      exact S.adj_iff a b
    exact ⟨structuralDecomposition_of_cover F S.carrier hF.1 hclass
      (fun u hu v hv => ((hcover v).resolve_left hv ⟨u,hu⟩).symm)⟩
  · obtain ⟨e⟩ := h7
    obtain ⟨H,hmax⟩ := (HeptagramBagSystem.of_antihole e).exists_maximal
    have hcomplete : ∀v∉H.carrier,H.IsCompleteVertex v := by
      intro v hv
      by_contra hn
      have hout : v∉H.carrier ∪ {x | H.IsCompleteVertex x} := fun h => h.elim hv hn
      let c := (F.graph.induce (H.carrier ∪ {x | H.IsCompleteVertex x})ᶜ).connectedComponentMk
        ⟨v,hout⟩
      exact hcut (hattach F hF hT H hmax c)
    exact ⟨structuralDecomposition_of_cover F H.carrier hF.1
      (Or.inl ⟨H.bag,H.axioms⟩)
      (fun u hu v hv => (hcomplete v hv ⟨u,hu⟩).symm)⟩

/-- Discarding the extra structural information gives the numerical certificate
used in the final coloring induction. -/
noncomputable def StructuralDecomposition.toCoreJoinCertificate
    {F : FinGraph} (s : StructuralDecomposition F)
    (hfree : ¬Nonempty (forbidden ↪g F.graph)) : CoreJoinCertificate F :=
  coreJoinCertificate_of_cover F s.carrier hfree s.complete
    s.core_class.numbers.1 s.core_class.numbers.2.1 s.core_class.numbers.2.2.some

theorem structuralInput_of_theorem14 (h : Theorem14) : StructuralInput := by
  intro F hF h7 hcut
  exact (h F hF h7 hcut).map (fun s => s.toCoreJoinCertificate hF.1)

end TwoP3
