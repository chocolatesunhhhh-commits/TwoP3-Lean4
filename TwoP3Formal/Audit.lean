import TwoP3Formal
import TwoP3Formal.ComponentNeighborhoodTheorems

/-! The exact final targets and their kernel dependencies. -/
#print TwoP3.Admissible
#print TwoP3.OddHoleFree
#print TwoP3.Theorem13
#print TwoP3.MainConclusion
#print TwoP3.ExtremalWitness
#print TwoP3.Theorem14
#print TwoP3.StructuralDecomposition
#print TwoP3.BasicCoreClass
#check TwoP3.theorem14
#check TwoP3.theorem13

-- These checks fail if either result still requires a structural input.
example : TwoP3.Theorem14 := TwoP3.theorem14
example : TwoP3.Theorem13 := TwoP3.theorem13

#print axioms TwoP3.antiC7_chromatic_number
#print axioms TwoP3.antiC7_clique_number
#print axioms TwoP3.T11_chromatic_number
#print axioms TwoP3.T11_clique_number
#print axioms TwoP3.antiC7EmbeddingT11
#print axioms TwoP3.chromaticNumber_join
#print axioms TwoP3.cliqueNum_join
#print axioms TwoP3.T11Blowup_chromatic_number
#print axioms TwoP3.T11Blowup_clique_number
#print axioms TwoP3.antiC7EmbeddingT11Blowup
#print axioms TwoP3.NormalizedHeptagramCore.chromatic_number
#print axioms TwoP3.NormalizedHeptagramCore.clique_number
#print axioms TwoP3.NormalizedHeptagramCore.antiC7Embedding
#print axioms TwoP3.forbiddenEmbeddingAntihole
#print axioms TwoP3.Admissible.compl_oddHoleFree_of_no_antiC7
#print axioms TwoP3.glueColoring
#print axioms TwoP3.clique_subset_one_side
#print axioms TwoP3.chromaticNumber_eq_max_iff_compatible_side_colorings
#print axioms TwoP3.CompliantSeparation.toSplit
#print axioms TwoP3.FinGraph.bound_and_equality_of_root_cases
#print axioms TwoP3.extremalWitness_chromatic_lower_bound
#print axioms TwoP3.CoreJoinCertificate.mainConclusion
#print axioms TwoP3.CoreJoinCertificate.extremalWitness
#print axioms TwoP3.theorem13_of_inputs
#print axioms TwoP3.T11_structural_branch
#print axioms TwoP3.HeptagramBagSystem.no_tail_confinement
#print axioms TwoP3.HeptagramBagSystem.tail_type_unique
#print axioms TwoP3.HeptagramBagSystem.specifiedTailPathObstruction
#print axioms TwoP3.HeptagramBagSystem.consecutive_V_adjacent_complete
#print axioms TwoP3.HeptagramBagSystem.compliantSeparation_of_noV_component
#print axioms TwoP3.HeptagramBagSystem.component_type_cases
#print axioms TwoP3.HeptagramBagSystem.component_central_opposite_paths
#print axioms TwoP3.HeptagramBagSystem.component_V_complete_opposite_boundary
#print axioms TwoP3.HeptagramBagSystem.component_one_type_side_boundary_complete
#print axioms TwoP3.HeptagramBagSystem.component_central_boundary_complete
#print axioms TwoP3.HeptagramBagSystem.one_type_region_four_bag_support
#print axioms TwoP3.HeptagramBagSystem.normalize_component
#print axioms TwoP3.HeptagramBagSystem.fixedCoreColoring_for_component
#print axioms TwoP3.HeptagramBagSystem.normalized_local_coloring_extension
#print axioms TwoP3.HeptagramBagSystem.component_core_coloring_extension
#print axioms TwoP3.heptagram_attachment_cutset
#print axioms TwoP3.theorem14
#print axioms TwoP3.theorem13
