import TwoP3Formal.CoreJoin
import TwoP3Formal.T11Cutset

namespace TwoP3
open SimpleGraph

/-- The complete join after every vertex outside the T11 bags is shown
to be complete to those bags. -/
noncomputable def coreJoinCertificate_of_T11
    (G : FinGraph) (S : T11BagSystem G.graph)
    (hfree : ¬Nonempty (forbidden ↪g G.graph))
    (hcomplete : ∀ v ∉ S.carrier, v ∈ S.completeSet) : CoreJoinCertificate G := by
  have heq : G.graph.induce S.carrier = T11Blowup S.bag := by
    ext u v
    exact S.adj_iff u v
  have hchi : (G.graph.induce S.carrier).chromaticNumber = 4 := by
    rw [heq]
    exact T11Blowup_chromatic_number S.bag S.surjective
  have homega : (G.graph.induce S.carrier).cliqueNum = 3 := by
    rw [heq]
    exact T11Blowup_clique_number S.bag S.surjective
  have he : Nonempty (antiC7 ↪g G.graph.induce S.carrier) := by
    rw [heq]
    exact ⟨antiC7EmbeddingT11Blowup S.bag S.surjective⟩
  exact coreJoinCertificate_of_cover G S.carrier hfree
    (fun u hu v hv => (hcomplete v hv ⟨u, hu⟩).symm) hchi homega he.some

/-- The entire T11 structural branch is derived from admissibility and
absence of a compliant cutset; no structural theorem is an input. -/
theorem T11_structural_branch (G : FinGraph) (hG : Admissible G.graph)
    (he : Nonempty (T11 ↪g G.graph)) (hcut : ¬Nonempty (CompliantSeparation G)) :
    Nonempty (CoreJoinCertificate G) := by
  obtain ⟨e⟩ := he
  obtain ⟨S, hmax⟩ := (T11BagSystem.of_embedding e).exists_maximal
  have hcover := S.covers_of_no_compliant G hG hmax hcut
  exact ⟨coreJoinCertificate_of_T11 G S hG.1
    (fun v hv => (hcover v).resolve_left hv)⟩

end TwoP3
