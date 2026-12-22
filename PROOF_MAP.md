# Proof map for the revised manuscript

The printed result numbers below refer to the current revision.
The formalization began with the December 10 manuscript. The formal proofs
are organized by mathematical argument and can differ in detail from the
written proofs. Theorem 1.4 uses only standard Lean foundations.
Theorem 1.3 also uses the chromatic consequence of the Strong Perfect Graph
Theorem stated in Theorem 1.1. The verification status is in `VERIFICATION.md`; running the checker produces `validation.txt`.

## Overview

The formalization uses actual graphs, induced subgraphs, paths, colorings and cutsets.
Seven- and eleven-bag indices use `Fin 7` and `Fin 11`, starting at zero;
manuscript types 5 and 6 therefore correspond to Lean indices 4 and 5.
Bag sizes, outside components and path lengths are unbounded.
Finite enumeration is used only for fixed bag-index and local adjacency configurations.

The sole external mathematical input is the required consequence of the
Strong Perfect Graph Theorem, `accepted_strongPerfectGraph`.
The modules below formalize attachment classification, tail-type uniqueness,
path obstructions, component types and neighborhood restrictions, global core
coloring, local recoloring, and gluing. Rotation and reflection relabel the
bags while preserving the fixed global coloring. See `VERIFICATION.md` for the release status. A fresh checker run writes
the complete build and kernel axiom checks to `validation.txt`.

## Reading conventions and statement fidelity

- All files below are in `TwoP3Formal/`. Names are in namespace `TwoP3`; most
  heptagram attachment endpoints are in `TwoP3.HeptagramBagSystem`.
- `FinGraph` represents an arbitrary finite simple graph, up to relabeling.
  `Admissible` means exclusion of induced `complement(2P3)` and every induced
  odd cycle of length at least five. It does not include a clique bound.
- `G ↪g H` is an induced graph embedding: both adjacency and nonadjacency are
  preserved. The join in `ExtremalWitness` is an actual graph, not a numerical
  placeholder. The witness explicitly requires `3 ≤ omega`.
- `FullHeptagram` contains all six manuscript axioms (S1)–(S6).
  `MultipartitePresentation` has a surjective bag map, so its parts are
  nonempty; zero parts force the factor to have no vertices.
- A `CompliantSeparation` includes two nonempty exclusive sides, their
  anticompleteness, and the required chromatic maximum equality.

## Section 4: attachments to a T11-type graph

| Manuscript step | Files and principal endpoints | Formal content |
| --- | --- | --- |
| T11 and arbitrary stable-bag blowups | `BasicGraphs.lean`, `Blowups.lean`; `T11Blowup_chromatic_number`, `T11Blowup_clique_number`, `antiC7EmbeddingT11Blowup` | Exact basic graph, four-coloring, clique number three, and an induced seven-antihole in every nonempty-bag blowup. |
| Single-vertex attachment, Claim 4.1 | `T11PatternCertificates.lean`, `T11Attachments.lean`; `T11BagSystem.single_vertex_attachment` | Certified local patterns are lifted to arbitrary bags. A twin enlarges the bag system; maximality excludes that alternative. |
| Connected attachment, Claim 4.2 | `T11CliquePairs.lean`, `T11ConnectedAttachments.lean`; `connected_attachment`, `connected_neighborLabels_card_le_three` | Unbounded paths and connected sets have the required clique pattern of at most three occupied bags. |
| Complete multipartite factor and boundary | `Multipartite.lean`, `T11Cutset.lean`; `completeSet_noCoP3`, `external_boundary_noCoP3` | Multipartite structure is derived from the forbidden induced graph. |
| Cutset and structural branch, Lemma 4.1 | `T11Connectivity.lean`, `T11Cutset.lean`, `T11CoreJoin.lean`; `compliantSeparation_of_external_component`, `covers_of_no_compliant`, `T11_structural_branch` | An external component yields a compliant separation. The full decomposition is assembled in the T11 case of `theorem14_of_heptagram_attachment` in `StructuralClassification.lean`. |

## Section 5 and Appendix A: heptagrams and tails

| Manuscript step | Files and principal endpoints | Formal content |
| --- | --- | --- |
| Heptagram axioms and Lemmas 5.1–5.3 | `HeptagramAxioms.lean`, `HeptagramNormalization.lean`; `FullHeptagram.exceptional_index`, `exists_normalized_rotation`, `common_neighbor` | The normalization and imported structural facts are proved from (S1)–(S6), without assuming K4-freeness. |
| Maximal heptagram and ambient core | `HeptagramSystems.lean`; `of_antihole`, `exists_maximal` | An induced antihole produces a genuine heptagram; finiteness supplies a maximal one. |
| Single-vertex classification, Lemma 5.5, Appendix A.1 | `HeptagramAttachments.lean`, `HeptagramUniversal.lean`, `HeptagramSix.lean`, `HeptagramFive.lean`, `HeptagramFour.lean`, `HeptagramClassification.lean`, `AmbientAttachments.lean`; `HeptagramBagSystem.single_vertex_classification` | All occupied-bag cases are treated. The five-bag case constructs T11; the four-bag case verifies every heptagram axiom after enlargement. |
| Y-vertices and the additional factor K | `YAttachments.lean`, `YStability.lean`, `Multipartite.lean` | Actual Y-neighborhood restrictions, same-type stability, and the complete multipartite factor are proved. |
| Definition of a tail and Remark 5.1 | `Tails.lean`; `IsTail`, `IsVVertex`, `IsTail.extra_neighbor_propagates`, `IsTail.later_not_V` | The tail is an actual induced walk with the six specified conditions. Later tail vertices are proved not to be V-vertices. |
| Connected sets containing no tail, Lemma 5.8, Appendix A.2 | `NoTailGeometry.lean`, `NoTailCompletion.lean`, `NoTailPathEnds.lean`, `NoTailPatternCertificates.lean`, `NoTail.lean`; `no_tail_confinement`, `find_tail_of_not_consecutive`, `noVConfinement` | A connected set with no contained tail is confined to three consecutive bags. The contrapositive constructs an actual contained tail. |
| Unique tail type, Lemma 5.9 | `UniqueTail.lean`, `HeptagramPreparatory.lean`; `tail_type_unique` | Two tails for one V-vertex have the same type. The final wrapper supplies the proved confinement lemma. |
| Corrected path obstruction, Lemma 5.10, Appendix A.3 | `PathObstruction.lean`, `PathObstructionWalks.lean`, `PathObstructionTails.lean`, `PathObstructionSymmetry.lean`, `PathObstructionTypeFive.lean`, `PathObstructionTypeSix.lean`, `PathObstructionTheorem.lean`; `specifiedTailPathObstruction` | Uses a V-vertex of the specified tail type at the start. The endpoint may itself be a V-vertex of another type. Both final endpoint-type cases are proved. |
| Tail neighborhood completeness, Lemma 5.11 | `TailNeighborhood.lean`; `IsTail.complete_near_opposites` | Derived from the actual tail conditions and heptagram axioms. |
| Consecutive V-types, Lemma 5.12 | `ConsecutiveTypes.lean`, `ConsecutiveComplete.lean`; `consecutive_V_adjacent_complete` | Actual adjacency and the shared-bag completeness conclusion. |

## Section 6: component geometry and coloring

| Manuscript step | Files and principal endpoints | Formal content |
| --- | --- | --- |
| Components without V-vertices, Lemmas 6.2–6.3 | `HeptagramComponentParity.lean`, `HeptagramConnectivity.lean`, `NoVBoundary.lean`, `HeptagramPreparatory.lean`; `compliantSeparation_of_noV_component` | Same-bag and distance-two parity, boundary vertices in K, separation, and the actual compliant cutset. |
| Types in one component, Lemma 6.4 | `AdjacentTypeRegions.lean`, `ThreeTypeExclusion.lean`, `ComponentTypes.lean`; `no_three_consecutive_V`, `component_type_cases` | A component contains V-vertices of one type or two consecutive types. The path restriction and three-type exclusion are supplied by proved lemmas. |
| Core support and central-to-opposite paths | `ComponentSupport.lean`, `ComponentOppositePaths.lean`, `ComponentOppositeParity.lean`, `ComponentCentralPaths.lean`; `two_type_region_neighbor_indices`, `component_central_opposite_paths` | The required bag-support restrictions, even path length, and intersection with the specified V-type. |
| Local non-V attachments and neighborhood completeness | `ComponentNeighborhoods.lean`, `BoundarySideCompleteness.lean`, `ComponentTypeNeighborhoods.lean`; `V_complete_opposite_boundary`, `V_opposite_neighborhood_eq`, `one_type_side_boundary_complete` | Completeness concerns a component and its own boundary, not the unrelated boundary of another component. |
| One-type parity and support, Lemma 6.7 | `SameTypeParity.lean`, `TailUnionParity.lean`, `SameTypeRegionParity.lean`, `InternalPathParity.lean`, `CentralMarkedOffsets.lean`, `OneTypePathParity.lean`, `OneTypeNoCrossing.lean`; `one_type_region_four_bag_support` | Arbitrarily long paths are split at the relevant vertices. The final support uses one of the two possible extra bags. |
| Normalize each component | `ComponentNormalization.lean`; `normalize_component`, `NormalizedComponentShape.local_shape` | Actual rotation or reflection gives type 4 alone or types 4 and 5 in zero-based notation. All support premises are discharged. |
| Fix one global coloring | `GlobalTypePalette.lean`, `FixedCoreColoring.lean`; `absent_type`, `fixedCoreColoring_for_component` | A globally absent type determines a four-color core palette; distinct new colors serve K. The palette fits the maximum of the two side chromatic numbers. |
| Preserve g while changing local labels | `FixedCoreColoring.lean`, `ComponentExtensionTransport.lean`; `FixedCoreColoring.rotate`, `FixedCoreColoring.reflect`, `component_extension_of_normalized` | Both transports retain exactly the same coloring function and core vertex set. |
| Harmonious local boundary, Claim 6.1.2 | `LocalBoundaryParts.lean`, `LocalBoundaryGeometry.lean`, `LocalBoundaryGeometryConstruction.lean`, `LocalBoundaryRawParity.lean`, `LocalBoundaryHarmonious.lean`; `LocalBoundaryGeometry.harmonious` | The nonempty small bag intersections and multipartite parts form the actual harmonious boundary in the component piece. |
| Match g on that boundary | `HarmoniousMatching.lean`, `CoreBoundaryColoring.lean`, `LocalBoundaryMatching.lean`; `FixedCoreColoring.exists_local_coloring_agree` | A local q-coloring is chosen to agree with the already fixed g. Empty parts do not require artificial colors. |
| Local recoloring, Claim 6.1.3 | `LocalExtension.lean`, `BoundaryDataTransport.lean`, `LocalBoundaryData.lean`, `LocalBoundarySets.lean`, `LocalBoundaryPalette.lean`; `BoundaryPartData.recolor`, `extend_one_part`, `extend_two_parts`, `LocalBoundaryGeometry.boundaryPartData`, `target_witness`, `starting_order` | Actual Kempe components are recolored inside the induced component piece. The generic lemmas have explicit parity/completeness hypotheses; the local geometry supplies them. Palette witnesses and the order of the two recolorings are proved using the unchanged g. |
| Assemble the normalized local extension | `NormalizedRecoloring.lean`, `NormalizedLocalExtension.lean`; `recolor_fixed_core`, `normalized_local_coloring_extension` | Connects the actual component geometry, initial boundary matching, and the one-/two-type recoloring. See `VERIFICATION.md` for the release status and the checker instructions in `README.md`. |
| Glue all components, Lemma 6.1 | `ComponentGluing.lean`, `HeptagramComponentGluing.lean`; `compliantSeparation_of_component_extensions`, `compliantSeparation_of_fixedCore_extensions` | A single fixed palette and core coloring are used for every component. The local extension requirement is supplied by the closed proof in `FinalTheorems.lean`. |

## Supporting color lemmas and final statements

`Harmonious.lean` and `SemiHarmonious.lean` implement the Section 2 color-matching
arguments; `Kempe.lean` supplies the actual two-color component swap.
`PathParity.lean` constructs an induced cycle from an induced path and an
external common neighbor. `PathParityAssembly.lean` and `MarkedParity.lean`
handle splitting paths and adding their parities.

The final statements can be read independently of the proof organization:

| Statement | Location | Meaning |
| --- | --- | --- |
| `Theorem13`, `MainConclusion`, `ExtremalWitness` | `Main.lean`, `Extremal.lean` | The exact chromatic bound and equality characterization, including the guard omega ≥ 3 and an induced seven-antihole joined to the required clique. |
| `Theorem14`, `StructuralDecomposition`, `BasicCoreClass` | `StructuralClassification.lean` | The full structural conclusion, with an actual heptagram or T11-type core and a complete multipartite factor on omega − 3 parts. `StructuralDecomposition.joinIso` exhibits the join isomorphism. |
| `theorem14`, `theorem13`, `heptagram_attachment_cutset` | `FinalTheorems.lean` | Closed final proofs. The structural theorem uses only standard Lean foundations; the main theorem also uses the accepted SPGT input. |
| `CoreJoinCertificate` | `StructuralConsequences.lean` | The numerical and induced-subgraph consequences used by the final induction. This is weaker data than `StructuralDecomposition`, and is not used as a substitute for the full statement of Theorem 1.4. |
| `theorem13_of_inputs`, `theorem14_of_heptagram_attachment` | `Main.lean`, `StructuralClassification.lean` | Checked deduction interfaces with explicit hypotheses. These modular inputs are discharged in `FinalTheorems.lean`, with only the explicitly accepted SPGT input remaining external. |

## Fixed-size certificates and the trust boundary

The finite certificates concern bag labels and selected local vertices, not the
order of the ambient graph. For example, a vertex has 2^11 possible adjacency
patterns to eleven selected T11 representatives. `T11PatternCertificates.lean`
checks the admissible alternatives or an explicit small forbidden induced
subgraph for each pattern. The attachment proof then varies the representatives
to obtain statements about every vertex in each arbitrary-size bag.

Similarly, the `NoTailPattern*` modules check fixed heptagram index configurations
and parity alternatives. The surrounding proofs work with actual walks and
connected subsets of an arbitrary finite graph. They use path decomposition and
induction rather than imposing an upper bound on path length or on the number of
outside vertices. The use of a small certificate therefore does not restrict the
result to small graphs.

These finite checks use kernel-checked `decide` proofs, including `decide +kernel`,
not `native_decide` or a trusted external program. Generated tables are not
assumed true merely because a program produced them.

The sole additional mathematical axiom is
`TwoP3.accepted_strongPerfectGraph` in `AcceptedSPGT.lean`. It states exactly the
chromatic consequence needed when neither the graph nor its complement has an
odd hole. This is Theorem 1.1 of the manuscript. The structural analysis is
proved independently of this assumption.

Ordinary Lean foundations such as `propext`, `Classical.choice`, and `Quot.sound`
remain part of the trust base. The source does not introduce additional graph
theorems as axioms. Interfaces such as `StructuralInput` and
`HeptagramAttachmentCutset` are propositions passed explicitly to deduction
lemmas. Their structural content is proved in `FinalTheorems.lean`; the final
`theorem14` and `theorem13` declarations take no such parameters.


