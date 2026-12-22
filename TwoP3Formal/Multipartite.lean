import TwoP3Formal.Forbidden
import TwoP3Formal.Join
import TwoP3Formal.Blowups

/-! The complete multipartite factor is constructed from the exclusion of an
induced complement of P3. No structural classification is assumed. -/

namespace TwoP3
open SimpleGraph

variable {V W U : Type*}

/-- An edge cannot have a third vertex nonadjacent to both ends. -/
def NoCoP3 (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → ¬G.Adj a c → ¬G.Adj b c → False

/-- A finite complete multipartite presentation, including the empty graph. -/
structure MultipartitePresentation (G : SimpleGraph V) where
  parts : ℕ
  bag : V → Fin parts
  bag_surjective : Function.Surjective bag
  graph_eq : G = (⊤ : SimpleGraph (Fin parts)).comap bag

def nonedgeSetoid (G : SimpleGraph V) (h : NoCoP3 G) : Setoid V where
  r a b := ¬G.Adj a b
  iseqv := {
    refl := fun a => G.loopless a
    symm := fun hab hba => hab hba.symm
    trans := by
      intro a b c hab hbc hac
      exact h a c b hac hab (fun hcb => hbc hcb.symm) }

/-- The equivalence classes of nonadjacency are the stable parts. -/
noncomputable def multipartite_of_noCoP3 [Finite V]
    (G : SimpleGraph V) (h : NoCoP3 G) : MultipartitePresentation G := by
  classical
  let s := nonedgeSetoid G h
  letI := Fintype.ofFinite (Quotient s)
  let e := Fintype.equivFin (Quotient s)
  refine {
    parts := Fintype.card (Quotient s)
    bag := fun v => e (Quotient.mk s v)
    bag_surjective := ?_
    graph_eq := ?_ }
  · intro i
    obtain ⟨q, hq⟩ := e.surjective i
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective q
    exact ⟨v, hq⟩
  · ext a b
    change G.Adj a b ↔ e (Quotient.mk s a) ≠ e (Quotient.mk s b)
    constructor
    · intro hab heq
      exact (Quotient.exact (e.injective heq) : ¬G.Adj a b) hab
    · intro hne
      by_contra hab
      exact hne (congrArg e (Quotient.sound hab))

/-- Two induced graphs complete to each other induce their complete join. -/
def joinInto {G : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph U}
    (e : H ↪g G) (f : F ↪g G)
    (hcross : ∀ a b, G.Adj (e a) (f b)) : join H F ↪g G where
  toFun := Sum.elim e f
  inj' := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (e.injective hab)
    · exact False.elim ((hcross a b).ne hab)
    · exact False.elim ((hcross b a).ne hab.symm)
    · exact congrArg Sum.inr (f.injective hab)
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · exact e.map_adj_iff
    · exact iff_true_intro (hcross a b)
    · exact iff_true_intro (hcross b a).symm
    · exact f.map_adj_iff

theorem forbidden_eq_join : forbidden = join P3ᶜ P3ᶜ := by
  ext (a | a) (b | b) <;>
    simp [forbidden, twoP3, SimpleGraph.sum, join, SimpleGraph.compl_adj]

/-- An edge and a vertex missing both ends form an induced complement of P3. -/
def coP3EmbeddingOfTriple {G : SimpleGraph V} (a b c : V)
    (hab : G.Adj a b) (hac : ¬G.Adj a c) (hbc : ¬G.Adj b c) : P3ᶜ ↪g G := by
  classical
  have hac' : a ≠ c := by intro h; subst c; exact hbc hab.symm
  have hbc' : b ≠ c := by intro h; subst c; exact hac hab
  have hca : ¬G.Adj c a := fun h => hac h.symm
  have hcb : ¬G.Adj c b := fun h => hbc h.symm
  let f : Fin 3 → V := ![a,c,b]
  refine { toFun := f, inj' := ?_, map_rel_iff' := ?_ }
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hab.ne, hab.ne.symm, hac', hac'.symm, hbc', hbc'.symm]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, P3, SimpleGraph.fromRel, SimpleGraph.compl_adj,
        hab, hab.symm, hac, hbc, hca, hcb]

theorem noCoP3_of_no_embedding {G : SimpleGraph V}
    (h : ¬Nonempty (P3ᶜ ↪g G)) : NoCoP3 G := by
  intro a b c hab hac hbc
  exact h ⟨coP3EmbeddingOfTriple a b c hab hac hbc⟩

/-- Proposition 5.1 and the analogous T11 claim share this argument. -/
theorem noCoP3_of_complete_to_core {G : SimpleGraph V}
    (hfree : ¬Nonempty (forbidden ↪g G)) (e : P3ᶜ ↪g G)
    (K : Set V) (hcomplete : ∀ v ∈ K, ∀ i, G.Adj v (e i)) :
    NoCoP3 (G.induce K) := by
  apply noCoP3_of_no_embedding
  rintro ⟨f⟩
  let f' : P3ᶜ ↪g G := (SimpleGraph.Embedding.induce K).comp f
  have hcross : ∀ i j, G.Adj (e i) (f' j) := by
    intro i j
    exact (hcomplete (f j) (f j).property i).symm
  have emb := joinInto e f' hcross
  apply hfree
  exact ⟨by simpa only [forbidden_eq_join] using emb⟩

noncomputable def multipartite_of_complete_to_core [Finite V]
    {G : SimpleGraph V} (hfree : ¬Nonempty (forbidden ↪g G))
    (e : P3ᶜ ↪g G) (K : Set V)
    (hcomplete : ∀ v ∈ K, ∀ i, G.Adj v (e i)) :
    MultipartitePresentation (G.induce K) :=
  multipartite_of_noCoP3 _ (noCoP3_of_complete_to_core hfree e K hcomplete)

/-- The first three vertices of the standard seven-antihole induce co-P3. -/
def coP3EmbeddingAntiC7 : P3ᶜ ↪g antiC7 where
  toFun := fun i => ⟨i.val, by omega⟩
  inj' := by intro i j h; exact Fin.ext (congrArg (fun z : Fin 7 => z.val) h)
  map_rel_iff' := by decide

noncomputable def multipartite_of_complete_to_antiC7 [Finite V]
    {G : SimpleGraph V} (hfree : ¬Nonempty (forbidden ↪g G))
    (e : antiC7 ↪g G) (K : Set V)
    (hcomplete : ∀ v ∈ K, ∀ i, G.Adj v (e i)) :
    MultipartitePresentation (G.induce K) :=
  multipartite_of_complete_to_core hfree (e.comp coP3EmbeddingAntiC7) K
    (fun v hv i => hcomplete v hv (coP3EmbeddingAntiC7 i))

end TwoP3
