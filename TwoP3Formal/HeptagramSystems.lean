import TwoP3Formal.Tails
import TwoP3Formal.HeptagramAttachments

namespace TwoP3
open SimpleGraph

theorem FullHeptagram.transport {V V' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {b : V → Fin 7}
    (h : FullHeptagram G b) (e : G ≃g G') :
    FullHeptagram G' (fun v => b (e.symm v)) where
  bag_surjective := h.bag_surjective.comp e.symm.surjective
  same_bag_nonadjacent := by
    intro u v huv hadj
    exact h.same_bag_nonadjacent (e.symm u) (e.symm v) huv
      (e.symm.map_rel_iff.mpr hadj)
  opposite_nonadjacent := by
    intro u v huv hadj
    exact h.opposite_nonadjacent (e.symm u) (e.symm v) huv
      (e.symm.map_rel_iff.mpr hadj)
  linked_consecutive := by
    intro i
    constructor
    · intro u hu
      obtain ⟨v, hv, huv⟩ := (h.linked_consecutive i).1 (e.symm u) hu
      exact ⟨e v, by simpa using hv, by simpa using e.map_rel_iff.mpr huv⟩
    · intro v hv
      obtain ⟨u, hu, huv⟩ := (h.linked_consecutive i).2 (e.symm v) hv
      exact ⟨e u, by simpa using hu, by simpa using e.map_rel_iff.mpr huv⟩
  linked_distance_two := by
    intro i
    constructor
    · intro u hu
      obtain ⟨v, hv, huv⟩ := (h.linked_distance_two i).1 (e.symm u) hu
      exact ⟨e v, by simpa using hv, by simpa using e.map_rel_iff.mpr huv⟩
    · intro v hv
      obtain ⟨u, hu, huv⟩ := (h.linked_distance_two i).2 (e.symm v) hv
      exact ⟨e u, by simpa using hu, by simpa using e.map_rel_iff.mpr huv⟩
  close_triangle := by
    intro i u v w hu hv hw huv hvw
    exact e.symm.map_rel_iff.mp (h.close_triangle i (e.symm u) (e.symm v) (e.symm w)
      hu hv hw (e.symm.map_rel_iff.mpr huv) (e.symm.map_rel_iff.mpr hvw))
  miss_triangle := by
    intro i u v w hu hv hw huv hvw huw
    exact h.miss_triangle i (e.symm u) (e.symm v) (e.symm w) hu hv hw
      (fun he => huv (e.symm.map_rel_iff.mp he))
      (fun he => hvw (e.symm.map_rel_iff.mp he)) (e.symm.map_rel_iff.mpr huw)
  cross_edges := by
    intro i u v w x hu hv hw hx huw hvx
    have hh := h.cross_edges i (e.symm u) (e.symm v) (e.symm w) (e.symm x)
      hu hv hw hx (e.symm.map_rel_iff.mpr huw) (e.symm.map_rel_iff.mpr hvx)
    exact hh.imp e.symm.map_rel_iff.mp e.symm.map_rel_iff.mp

theorem fullHeptagram_pattern : FullHeptagram heptaPattern id := by
  constructor
  · exact Function.surjective_id
  · decide
  · decide
  · unfold BagsLinked
    decide
  · unfold BagsLinked
    decide
  · decide
  · decide
  · decide

noncomputable def embeddingRangeIso {V V' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ↪g G') : G ≃g G'.induce (Set.range e) where
  toEquiv := Equiv.ofInjective e e.injective
  map_rel_iff' := e.map_rel_iff

namespace HeptagramBagSystem
variable {V : Type*} {G : SimpleGraph V}

noncomputable def of_antihole (e : antiC7 ↪g G) : HeptagramBagSystem G := by
  let f := e.comp heptaPatternToAntiC7
  let iso := embeddingRangeIso f
  exact {
    carrier := Set.range f
    bag := fun v => iso.symm v
    axioms := fullHeptagram_pattern.transport iso }

def IsMaximal (H : HeptagramBagSystem G) : Prop :=
  ∀ H' : HeptagramBagSystem G, H.carrier ⊆ H'.carrier → H'.carrier = H.carrier

theorem exists_maximal [Finite V] (H : HeptagramBagSystem G) :
    ∃ H' : HeptagramBagSystem G, H'.IsMaximal := by
  classical
  let Supports := {W : Set V // ∃ M : HeptagramBagSystem G, M.carrier = W}
  letI : Nonempty Supports := ⟨⟨H.carrier, H, rfl⟩⟩
  obtain ⟨W, hW⟩ := Finite.exists_max (fun W : Supports => W.val.ncard)
  obtain ⟨H', hH'⟩ := W.property
  refine ⟨H', ?_⟩
  intro H'' hsub
  have hle := hW ⟨H''.carrier, H'', rfl⟩
  rw [← hH'] at hle
  exact (Set.eq_of_subset_of_ncard_le hsub hle).symm

def vertexExtensionEmbedding (H : HeptagramBagSystem G) (v : V)
    (hv : v ∉ H.carrier) :
    VertexExtension (G.induce H.carrier) (fun w => G.Adj v w) ↪g G where
  toFun
    | none => v
    | some w => w.val
  inj' := by
    rintro (a | a) (b | b) h
    · rfl
    · have heq : v = b.val := h
      exact False.elim (hv (heq.symm ▸ b.property))
    · have heq : a.val = v := h
      exact False.elim (hv (heq ▸ a.property))
    · exact congrArg some (Subtype.ext h)
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · exact iff_false_intro (G.loopless v)
    · rfl
    · exact G.adj_comm a.val v
    · rfl

theorem vertexExtension_admissible (H : HeptagramBagSystem G)
    (hG : Admissible G) (v : V) (hv : v ∉ H.carrier) :
    Admissible (VertexExtension (G.induce H.carrier) (fun w => G.Adj v w)) :=
  hG.of_embedding (H.vertexExtensionEmbedding v hv)

private theorem ySupport_misses_near (t i : Fin 7)
    (hi : i = t - 2 ∨ i = t - 1 ∨ i = t + 1 ∨ i = t + 2) :
    ¬YSupport t i := by
  revert t i
  decide

/-- A Y-vertex is a V-vertex via its one-vertex, zero-edge tail. -/
theorem nil_isTail_of_Y (H : HeptagramBagSystem G) (v : V) (hv : v ∉ H.carrier)
    (t : Fin 7)
    (hy : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) t) :
    H.IsTail t (SimpleGraph.Walk.nil : G.Walk v v) := by
  have hs : ∀ w : H.carrier, G.Adj v w → YSupport t (H.bag w) := by
    intro w hw
    exact (hy.support (H.bag w)).mp ⟨w, rfl, hw⟩
  refine {
    induced := ?_
    even_length := by exact ⟨0, rfl⟩
    outside := ?_
    first_minus := (hy.support (t - 3)).mpr (by simp [YSupport])
    first_plus := (hy.support (t + 3)).mpr (by simp [YSupport])
    later_miss_opposite := ?_
    miss_near := ?_
    miss_one_two := ?_
    last_central := (hy.support t).mpr (by simp [YSupport])
    earlier_miss_central := ?_
    opposite_complete := hy.opposite_complete
    minus_misses_plus := hy.minus_misses_plus
    plus_misses_minus := hy.plus_misses_minus
    central_complete := hy.central_complete }
  · refine ⟨by simp, ?_⟩
    intro i j _ _ hij
    exact False.elim (G.loopless v hij)
  · intro k _
    exact hv
  · intro k hk0 hkl
    simp only [SimpleGraph.Walk.length_nil] at hkl
    omega
  · intro k _ w hw hadj
    apply ySupport_misses_near t (H.bag w) _ (hs w hadj)
    rcases hw with hw | hw
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (Or.inl hw))
  · refine ⟨t - 2, Or.inl rfl, ?_⟩
    intro k _ w hw hadj
    exact ySupport_misses_near t (H.bag w) (Or.inl hw) (hs w hadj)
  · intro k hk
    simp only [SimpleGraph.Walk.length_nil] at hk
    omega

theorem isVVertex_of_Y (H : HeptagramBagSystem G) (v : V) (hv : v ∉ H.carrier)
    (t : Fin 7)
    (hy : IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) t) :
    H.IsVVertex t v := ⟨v, SimpleGraph.Walk.nil, H.nil_isTail_of_Y v hv t hy⟩

/-- The consecutive pair in a Y-neighborhood determines every tail type. -/
theorem tail_type_of_Y (H : HeptagramBagSystem G) {v w : V} (t j : Fin 7)
    (hy : IsYAttachment (G.induce H.carrier) H.bag (fun x => G.Adj v x) t)
    {p : G.Walk v w} (hp : H.IsTail j p) : j = t := by
  have hm : YSupport t (j - 3) := (hy.support (j - 3)).mp hp.first_minus
  have hp' : YSupport t (j + 3) := (hy.support (j + 3)).mp hp.first_plus
  have hfinite : ∀ t j : Fin 7, YSupport t (j - 3) → YSupport t (j + 3) → j = t := by
    decide
  exact hfinite t j hm hp'

/-- A maximal ambient heptagram cannot be enlarged by absorbing one
external vertex. This connects the one-vertex classification to maximality. -/
theorem no_vertex_extension_of_maximal (H : HeptagramBagSystem G)
    (hmax : H.IsMaximal) (v : V) (hv : v ∉ H.carrier)
    (b : Option H.carrier → Fin 7)
    (hnew : FullHeptagram
      (VertexExtension (G.induce H.carrier) (fun w => G.Adj v w)) b) : False := by
  let e := H.vertexExtensionEmbedding v hv
  let iso := embeddingRangeIso e
  let H' : HeptagramBagSystem G := {
    carrier := Set.range e
    bag := fun x => b (iso.symm x)
    axioms := hnew.transport iso }
  have hsub : H.carrier ⊆ H'.carrier := by
    intro w hw
    exact ⟨some ⟨w, hw⟩, rfl⟩
  have heq := hmax H' hsub
  have hv' : v ∈ H'.carrier := ⟨none, rfl⟩
  exact hv (heq ▸ hv')

end HeptagramBagSystem
end TwoP3
