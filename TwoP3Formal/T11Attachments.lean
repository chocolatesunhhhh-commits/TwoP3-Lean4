import TwoP3Formal.T11PatternCertificates
import TwoP3Formal.Blowups

/-!
# Attachments to arbitrary `T11` bags

The finite extension classification is lifted to nonempty stable bags by
replacing one representative at a time. In particular, bags are not assumed to
be singletons or to be homogeneous with respect to the external vertex. The
homogeneity conclusion for a nonclique attachment is proved here.
-/

namespace TwoP3
open SimpleGraph

/-- The twelve rigid patterns: the universal neighborhood and the eleven twin
neighborhoods. -/
def T11StrongPattern : Option (Fin 11) → Fin 11 → Bool
  | none, _ => true
  | some k, i => decide (T11.Adj k i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Changing a single bit of a rigid pattern produces an inadmissible pattern.
This is a check of only `12 * 11 * 2` changes to explicit neighborhoods. -/
theorem T11StrongPattern_update_rigid :
    ∀ k i c, T11GoodPattern (Function.update (T11StrongPattern k) i c) →
      Function.update (T11StrongPattern k) i c = T11StrongPattern k := by
  decide +kernel

/-- The image of a surjective bag map is an induced `T11`-type subgraph. -/
structure T11BagSystem {V : Type*} (G : SimpleGraph V) where
  carrier : Set V
  bag : carrier → Fin 11
  surjective : Function.Surjective bag
  adj_iff : ∀ a b : carrier, G.Adj a b ↔ T11.Adj (bag a) (bag b)

namespace T11BagSystem
variable {V : Type*} {G : SimpleGraph V}

/-- Inclusion into the ambient graph is an induced embedding of the blowup. -/
def embedding (S : T11BagSystem G) : T11Blowup S.bag ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := S.adj_iff _ _

/-- A concrete induced `T11` gives a bag system with singleton bags. -/
noncomputable def of_embedding (e : T11 ↪g G) : T11BagSystem G where
  carrier := Set.range e
  bag a := Classical.choose a.property
  surjective := by
    intro i
    refine ⟨⟨e i, ⟨i, rfl⟩⟩, ?_⟩
    exact e.injective (Classical.choose_spec (show e i ∈ Set.range e from ⟨i, rfl⟩))
  adj_iff := by
    intro a b
    have ha : e (Classical.choose a.property) = a.val := Classical.choose_spec a.property
    have hb : e (Classical.choose b.property) = b.val := Classical.choose_spec b.property
    change G.Adj a.val b.val ↔ _
    simpa only [ha, hb] using
      (e.map_adj_iff (v := Classical.choose a.property) (w := Classical.choose b.property))

/-- The vertices complete to all eleven bags. -/
def completeSet (S : T11BagSystem G) : Set V :=
  {v | ∀ a : S.carrier, G.Adj v a}

/-- Inclusion maximality among induced `T11`-type subgraphs. -/
def IsMaximal (S : T11BagSystem G) : Prop :=
  ∀ S' : T11BagSystem G, S.carrier ⊆ S'.carrier → S'.carrier = S.carrier

/-- A largest bag system exists in every finite graph containing one. -/
theorem exists_maximal [Finite V] (S : T11BagSystem G) :
    ∃ S' : T11BagSystem G, S'.IsMaximal := by
  classical
  let Supports := {W : Set V // ∃ M : T11BagSystem G, M.carrier = W}
  letI : Nonempty Supports := ⟨⟨S.carrier, S, rfl⟩⟩
  obtain ⟨W, hW⟩ := Finite.exists_max (fun W : Supports => W.val.ncard)
  obtain ⟨S', hS'⟩ := W.property
  refine ⟨S', ?_⟩
  intro S'' hsub
  apply (Set.eq_of_subset_of_ncard_le hsub ?_).symm
  have h := hW ⟨S''.carrier, S'', rfl⟩
  simpa only [hS'] using h

/-- Selecting one vertex in each bag produces a certified neighborhood pattern. -/
theorem goodPattern_of_representatives [DecidableRel G.Adj] (S : T11BagSystem G)
    (hG : Admissible G) {v : V} (hv : v ∉ S.carrier)
    (s : Fin 11 → S.carrier) (hs : ∀ i, S.bag (s i) = i) :
    T11GoodPattern (fun i => decide (G.Adj v (s i))) := by
  classical
  let p : Fin 11 → Bool := fun i => decide (G.Adj v (s i))
  let f : Option (Fin 11) → V := fun i => i.elim v (fun j => s j)
  have hinj : Function.Injective f := by
    rintro (_ | i) (_ | j) h
    · rfl
    · change v = (s j).val at h
      exact (hv (h.symm ▸ (s j).property)).elim
    · change (s i).val = v at h
      exact (hv (h ▸ (s i).property)).elim
    · apply congrArg some
      have h' : s i = s j := Subtype.ext h
      have hb := congrArg S.bag h'
      simpa only [hs] using hb
  have hadj : ∀ i j, G.Adj (f i) (f j) ↔ (T11Extension p).Adj i j := by
    rintro (_ | i) (_ | j)
    · exact iff_false_intro (G.loopless v)
    · change G.Adj v (s j) ↔ decide (G.Adj v (s j)) = true
      simp
    · change G.Adj (s i) v ↔ decide (G.Adj v (s i)) = true
      simp only [decide_eq_true_eq, G.adj_comm]
    · change G.Adj (s i) (s j) ↔ T11.Adj i j
      rw [S.adj_iff, hs, hs]
  exact T11Extension_goodPattern p (hG.of_embedding
    { toFun := f, inj' := hinj, map_rel_iff' := hadj _ _ })

/-- A rigid representative pattern determines adjacency to every vertex in
every bag, including bags that initially could have been partial. -/
theorem strongPattern_all_vertices [DecidableRel G.Adj] (S : T11BagSystem G)
    (hG : Admissible G) {v : V} (hv : v ∉ S.carrier)
    (s : Fin 11 → S.carrier) (hs : ∀ i, S.bag (s i) = i)
    (k : Option (Fin 11))
    (hk : (fun i => decide (G.Adj v (s i))) = T11StrongPattern k) :
    ∀ a : S.carrier, decide (G.Adj v a) = T11StrongPattern k (S.bag a) := by
  classical
  intro a
  let s' : Fin 11 → S.carrier := Function.update s (S.bag a) a
  have hs' : ∀ i, S.bag (s' i) = i := by
    intro i
    by_cases hi : i = S.bag a
    · subst i
      simp [s']
    · simp [s', Function.update_of_ne hi, hs]
  have hp := S.goodPattern_of_representatives hG hv s' hs'
  have hpat : (fun i => decide (G.Adj v (s' i))) =
      Function.update (T11StrongPattern k) (S.bag a) (decide (G.Adj v a)) := by
    funext i
    by_cases hi : i = S.bag a
    · subst i
      simp [s']
    · simp only [s', Function.update_of_ne hi]
      exact congrFun hk i
  rw [hpat] at hp
  have hr := T11StrongPattern_update_rigid k (S.bag a) (decide (G.Adj v a)) hp
  have heq := congrFun hr (S.bag a)
  simpa only [Function.update_self] using heq

/-- If an external vertex meets two nonadjacent, distinct bags, then it is
complete to the entire bag system or can be inserted as a twin into one bag. -/
theorem universal_or_twin_of_nonadjacent_bags (S : T11BagSystem G)
    (hG : Admissible G) {v : V} (hv : v ∉ S.carrier)
    {a b : S.carrier} (ha : G.Adj v a) (hb : G.Adj v b)
    (hab : S.bag a ≠ S.bag b) (hnadj : ¬G.Adj a b) :
    v ∈ S.completeSet ∨
      ∃ k : Fin 11, ∀ c : S.carrier, G.Adj v c ↔ T11.Adj k (S.bag c) := by
  classical
  let s : Fin 11 → S.carrier :=
    Function.update (Function.update (Function.surjInv S.surjective) (S.bag a) a)
      (S.bag b) b
  have hs : ∀ i, S.bag (s i) = i := by
    intro i
    by_cases hib : i = S.bag b
    · subst i
      simp [s]
    · by_cases hia : i = S.bag a
      · subst i
        simp [s, hab]
      · simp [s, Function.update_of_ne hib, Function.update_of_ne hia,
          Function.surjInv_eq]
  have hsa : s (S.bag a) = a := by simp [s, hab]
  have hsb : s (S.bag b) = b := by simp [s]
  rcases S.goodPattern_of_representatives hG hv s hs with hu | ⟨k, ht⟩ | hc
  · left
    have hp : (fun i => decide (G.Adj v (s i))) = T11StrongPattern none := by
      funext i
      exact hu i
    intro c
    have h := S.strongPattern_all_vertices hG hv s hs none hp c
    exact of_decide_eq_true h
  · right
    refine ⟨k, ?_⟩
    have hp : (fun i => decide (G.Adj v (s i))) = T11StrongPattern (some k) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simpa only [T11StrongPattern, decide_eq_true_eq] using ht i
    intro c
    have h := S.strongPattern_all_vertices hG hv s hs (some k) hp c
    simpa only [T11StrongPattern, decide_eq_decide] using h
  · exact (hnadj ((S.adj_iff a b).mpr
      (hc (S.bag a) (S.bag b) (by simpa [hsa] using ha)
        (by simpa [hsb] using hb) hab))).elim

/-- Insert a vertex whose neighborhood agrees with one of the eleven bags. -/
noncomputable def insertTwin (S : T11BagSystem G) {v : V}
    (_hv : v ∉ S.carrier) (k : Fin 11)
    (ht : ∀ a : S.carrier, G.Adj v a ↔ T11.Adj k (S.bag a)) : T11BagSystem G := by
  classical
  let bag' : {x : V // x ∈ insert v S.carrier} → Fin 11 := fun a =>
    if ha : a.val ∈ S.carrier then S.bag ⟨a.val, ha⟩ else k
  refine { carrier := insert v S.carrier, bag := bag', surjective := ?_, adj_iff := ?_ }
  · intro i
    obtain ⟨a, ha⟩ := S.surjective i
    refine ⟨⟨a.val, Set.mem_insert_of_mem v a.property⟩, ?_⟩
    simpa only [bag', dif_pos a.property] using ha
  · intro a b
    by_cases ha : a.val ∈ S.carrier
    · by_cases hb : b.val ∈ S.carrier
      · simpa only [bag', dif_pos ha, dif_pos hb] using
          S.adj_iff ⟨a.val, ha⟩ ⟨b.val, hb⟩
      · have hbeq : b.val = v := (Set.mem_insert_iff.mp b.property).resolve_right hb
        simp only [bag', dif_pos ha, dif_neg hb]
        change G.Adj a.val b.val ↔ T11.Adj (S.bag ⟨a.val, ha⟩) k
        rw [hbeq]
        exact (G.adj_comm _ _).trans ((ht ⟨a.val, ha⟩).trans (T11.adj_comm _ _))
    · have haeq : a.val = v := (Set.mem_insert_iff.mp a.property).resolve_right ha
      by_cases hb : b.val ∈ S.carrier
      · simp only [bag', dif_neg ha, dif_pos hb]
        change G.Adj a.val b.val ↔ T11.Adj k (S.bag ⟨b.val, hb⟩)
        rw [haeq]
        exact ht ⟨b.val, hb⟩
      · have hbeq : b.val = v := (Set.mem_insert_iff.mp b.property).resolve_right hb
        simp only [bag', dif_neg ha, dif_neg hb]
        change G.Adj a.val b.val ↔ T11.Adj k k
        rw [haeq, hbeq]
        simp

/-- Claim `clm:t11-vertex` of the manuscript, with genuine arbitrary-size bags.
An external nonuniversal vertex cannot meet two distinct anticomplete bags of a
maximal `T11`-type subgraph. -/
theorem single_vertex_attachment (S : T11BagSystem G)
    (hG : Admissible G) (hmax : S.IsMaximal)
    {v : V} (hv : v ∉ S.carrier) (hvK : v ∉ S.completeSet)
    {a b : S.carrier} (ha : G.Adj v a) (hb : G.Adj v b) :
    G.Adj a b ∨ S.bag a = S.bag b := by
  by_cases hab : S.bag a = S.bag b
  · exact Or.inr hab
  · by_cases hn : G.Adj a b
    · exact Or.inl hn
    · rcases S.universal_or_twin_of_nonadjacent_bags hG hv ha hb hab hn with
        hK | ⟨k, ht⟩
      · exact (hvK hK).elim
      · let S' := S.insertTwin hv k ht
        have hinc : S.carrier ⊆ S'.carrier := Set.subset_insert v S.carrier
        have heq := hmax S' hinc
        have hv' : v ∈ S'.carrier := Set.mem_insert v S.carrier
        exact (hv (heq ▸ hv')).elim

end T11BagSystem
end TwoP3
