import TwoP3Formal.AcceptedSPGT
import TwoP3Formal.T11CoreJoin
import TwoP3Formal.HeptagramSystems
import TwoP3Formal.ComponentGluing

/-! Modular assembly of the structural theorem from the attachment lemma.
`FinalTheorems.lean` proves the attachment input from the complete path,
neighborhood, parity, and local-coloring development. -/
namespace TwoP3
open SimpleGraph

/-- The attachment-cutset proposition proved as `heptagram_attachment_cutset`
in `FinalTheorems.lean`. It is a target proposition, not an axiom. -/
def HeptagramAttachmentCutset : Prop :=
  ∀ (G : FinGraph), Admissible G.graph → ¬Nonempty (T11 ↪g G.graph) →
    ∀ H : HeptagramBagSystem G.graph, H.IsMaximal →
      ∀ _ : OutsideComponent G.graph (H.carrier ∪ {v | H.IsCompleteVertex v}),
        Nonempty (CompliantSeparation G)

theorem structural_of_heptagram_attachment
    (hattach : HeptagramAttachmentCutset) : StructuralInput := by
  classical
  intro G hG h7 hcut
  by_cases hT : Nonempty (T11 ↪g G.graph)
  · exact T11_structural_branch G hG hT hcut
  · obtain ⟨e⟩ := h7
    obtain ⟨H, hmax⟩ := (HeptagramBagSystem.of_antihole e).exists_maximal
    have hcomplete : ∀ v ∉ H.carrier, H.IsCompleteVertex v := by
      intro v hv
      by_contra hn
      have hout : v ∉ H.carrier ∪ {w | H.IsCompleteVertex w} :=
        fun h => h.elim hv hn
      let c : OutsideComponent G.graph (H.carrier ∪ {w | H.IsCompleteVertex w}) :=
        (G.graph.induce (H.carrier ∪ {w | H.IsCompleteVertex w})ᶜ).connectedComponentMk
          ⟨v, hout⟩
      exact hcut (hattach G hG hT H hmax c)
    exact ⟨coreJoinCertificate_of_heptagram G H.carrier hG.1
      (fun u hu v hv => (hcomplete v hv ⟨u, hu⟩).symm) H.bag H.axioms⟩

/-- The modular deduction from the attachment lemma and the accepted SPGT.
The closed application is `TwoP3.theorem13` in `FinalTheorems.lean`. -/
theorem theorem13_of_heptagram_attachment (hattach : HeptagramAttachmentCutset) :
    Theorem13 :=
  theorem13_of_structure (structural_of_heptagram_attachment hattach)

end TwoP3
