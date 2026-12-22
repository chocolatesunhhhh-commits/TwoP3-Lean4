import TwoP3Formal.Compliance
import TwoP3Formal.Extremal
import TwoP3Formal.Blowups

/-!
# Consequences of the structural complete-join certificate

The certificate specifies an actual graph isomorphism to a core joined with a
complete multipartite factor. Its conclusions are derived from join additivity
and the invariance of stable-bag blowups. An induced antihole in the core and one
representative from each factor bag provide the extremal induced subgraph.
-/

namespace TwoP3

/-- Induced embeddings of both factors induce an embedding of their complete joins. -/
def joinEmbedding {α β γ δ : Type*}
    {G₁ : SimpleGraph α} {H₁ : SimpleGraph β}
    {G₂ : SimpleGraph γ} {H₂ : SimpleGraph δ}
    (f : G₁ ↪g G₂) (g : H₁ ↪g H₂) : join G₁ H₁ ↪g join G₂ H₂ where
  toFun := Sum.map f g
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (f.injective (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (g.injective (Sum.inr.inj h))
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · exact f.map_adj_iff
    · exact Iff.rfl
    · exact Iff.rfl
    · exact g.map_adj_iff

/-- The structural output for the antihole-containing case. The factor is an
actual complete multipartite graph given by a surjective stable-bag map. -/
structure CoreJoinCertificate (G : FinGraph) where
  core : FinGraph
  factor : FinGraph
  parts : ℕ
  bag : Fin factor.order → Fin parts
  bag_surjective : Function.Surjective bag
  factor_eq : factor.graph = (⊤ : SimpleGraph (Fin parts)).comap bag
  core_chi : core.chi = 4
  core_omega : core.omega = 3
  core_antihole : antiC7 ↪g core.graph
  iso : G.graph ≃g join core.graph factor.graph

namespace CoreJoinCertificate

variable {G : FinGraph}

theorem factor_chromaticNumber (s : CoreJoinCertificate G) :
    s.factor.graph.chromaticNumber = (s.parts : ℕ∞) := by
  rw [s.factor_eq, chromaticNumber_comap_surjective _ s.bag s.bag_surjective]
  simp

theorem factor_chi (s : CoreJoinCertificate G) : s.factor.chi = s.parts := by
  unfold FinGraph.chi
  rw [s.factor_chromaticNumber, ENat.toNat_coe]

theorem factor_omega (s : CoreJoinCertificate G) : s.factor.omega = s.parts := by
  unfold FinGraph.omega
  rw [s.factor_eq, cliqueNum_comap_surjective _ s.bag s.bag_surjective]
  simp [cliqueNum_top]

theorem chromaticNumber_eq (s : CoreJoinCertificate G) :
    G.graph.chromaticNumber = ((4 + s.parts : ℕ) : ℕ∞) := by
  have hiso : G.graph.chromaticNumber =
      (join s.core.graph s.factor.graph).chromaticNumber :=
    le_antisymm
      (SimpleGraph.chromaticNumber_mono_of_embedding s.iso.toEmbedding)
      (SimpleGraph.chromaticNumber_mono_of_embedding s.iso.symm.toEmbedding)
  rw [hiso, chromaticNumber_join, ← s.core.coe_chi, s.core_chi, s.factor_chromaticNumber]
  simp

/-- The color requirement of the whole graph is computed from the structure. -/
theorem chi_eq (s : CoreJoinCertificate G) : G.chi = 4 + s.parts := by
  change G.graph.chromaticNumber.toNat = 4 + s.parts
  rw [s.chromaticNumber_eq, ENat.toNat_coe]

/-- The maximum clique size of the whole graph is computed from the structure. -/
theorem omega_eq (s : CoreJoinCertificate G) : G.omega = 3 + s.parts := by
  have hiso : G.graph.cliqueNum = (join s.core.graph s.factor.graph).cliqueNum :=
    Nat.le_antisymm (cliqueNum_le_of_hom s.iso.toEmbedding.toHom)
      (cliqueNum_le_of_hom s.iso.symm.toEmbedding.toHom)
  change G.graph.cliqueNum = _
  rw [hiso, cliqueNum_join]
  change s.core.omega + s.factor.omega = 3 + s.parts
  rw [s.core_omega, s.factor_omega]

theorem gap_eq (s : CoreJoinCertificate G) : G.chi = G.omega + 1 := by
  rw [s.chi_eq, s.omega_eq]
  omega

/-- Select one vertex from every nonempty factor bag. The selected vertices
form an induced complete graph with one vertex per part. -/
noncomputable def factorCliqueEmbedding (s : CoreJoinCertificate G) :
    (⊤ : SimpleGraph (Fin s.parts)) ↪g s.factor.graph := by
  rw [s.factor_eq]
  exact comapSectionEmbedding (⊤ : SimpleGraph (Fin s.parts)) s.bag s.bag_surjective

/-- The antihole in the core and the selected factor representatives give the
extremal induced graph in the original graph. -/
noncomputable def extremalEmbedding (s : CoreJoinCertificate G) :
    extremalGraph s.parts ↪g G.graph :=
  s.iso.symm.toEmbedding.comp (joinEmbedding s.core_antihole s.factorCliqueEmbedding)

theorem extremalWitness (s : CoreJoinCertificate G) : ExtremalWitness G G.omega := by
  have hparts : G.omega - 3 = s.parts := by rw [s.omega_eq]; omega
  refine ⟨?_, ?_⟩
  · rw [s.omega_eq]
    omega
  · rw [hparts]
    exact ⟨s.extremalEmbedding⟩

/-- The structural certificate implies both the numerical bound and the exact
extremal characterization required by the main theorem. -/
theorem mainConclusion (s : CoreJoinCertificate G) : MainConclusion G := by
  exact ⟨s.gap_eq.le, (fun _ => s.extremalWitness), (fun _ => s.gap_eq)⟩

end CoreJoinCertificate

end TwoP3
