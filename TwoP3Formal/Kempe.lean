import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.ConcreteColorings
import Mathlib.Data.Fintype.Lattice
import TwoP3Formal.Separation

/-!
# Induced paths and Kempe recoloring

The definitions in this file use actual graph walks. An induced walk is a
vertex-simple walk with no edge between nonconsecutive vertices. Swapping two
colors on one component of their induced subgraph preserves properness.
-/

namespace TwoP3

open SimpleGraph

variable {V W C : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A path with no chord, including the path of length zero. -/
def InducedWalk {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ i j, i ≤ p.length → j ≤ p.length →
    G.Adj (p.getVert i) (p.getVert j) → i + 1 = j ∨ j + 1 = i

/-- Only the endpoints of a walk may belong to `S`. -/
def InteriorOutside {u v : V} (p : G.Walk u v) (S : Set V) : Prop :=
  ∀ i, 0 < i → i < p.length → p.getVert i ∉ S

@[simp] theorem walk_length_take {u v : V} (p : G.Walk u v) (n : ℕ) :
    (p.take n).length = min n p.length := by
  induction p generalizing n with
  | nil => cases n <;> simp [SimpleGraph.Walk.take]
  | cons h p ih =>
    cases n with
    | zero => simp [SimpleGraph.Walk.take]
    | succ n => simp [SimpleGraph.Walk.take, ih, Nat.succ_min_succ]

@[simp] theorem walk_length_drop {u v : V} (p : G.Walk u v) (n : ℕ) :
    (p.drop n).length = p.length - n := by
  induction p generalizing n with
  | nil => cases n <;> simp [SimpleGraph.Walk.drop]
  | cons h p ih =>
    cases n with
    | zero => simp [SimpleGraph.Walk.drop]
    | succ n => simp [SimpleGraph.Walk.drop, ih]

@[simp] theorem walk_getVert_map (f : G →g H) {u v : V} (p : G.Walk u v) (n : ℕ) :
    (p.map f).getVert n = f (p.getVert n) := by
  induction p generalizing n with
  | nil => rfl
  | cons h p ih => cases n <;> simp [SimpleGraph.Walk.getVert, ih]

/-- A shortest walk is an induced path. -/
theorem inducedWalk_of_shortest {u v : V} (p : G.Walk u v)
    (hmin : ∀ q : G.Walk u v, p.length ≤ q.length) : InducedWalk p := by
  have hd : p.length = G.dist u v := by
    obtain ⟨q, hq⟩ := (show G.Reachable u v from ⟨p⟩).exists_walk_length_eq_dist
    exact le_antisymm (hq ▸ hmin q) (G.dist_le p)
  refine ⟨p.isPath_of_length_eq_dist hd, ?_⟩
  intro i j hi hj hij
  have hneq : i ≠ j := fun heq => hij.ne (congrArg p.getVert heq)
  have hforward : ∀ i j, i ≤ p.length → j ≤ p.length → i < j →
      G.Adj (p.getVert i) (p.getVert j) → i + 1 = j := by
    intro i j hi hj hlt hadj
    have h := hmin ((p.take i).append (hadj.toWalk.append (p.drop j)))
    simp only [SimpleGraph.Walk.length_append, walk_length_take, walk_length_drop,
      SimpleGraph.Adj.toWalk, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h
    rw [Nat.min_eq_left hi] at h
    omega
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · exact Or.inl (hforward i j hi hj hlt hij)
  · exact Or.inr (hforward j i hj hi hgt hij.symm)

theorem inducedWalk_of_length_eq_dist {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) : InducedWalk p :=
  inducedWalk_of_shortest p (fun q => hp ▸ G.dist_le q)

/-- Graph embeddings preserve induced paths. -/
theorem InducedWalk.map {u v : V} {p : G.Walk u v} (hp : InducedWalk p)
    (f : G ↪g H) : InducedWalk (p.map f.toHom) := by
  refine ⟨SimpleGraph.Walk.map_isPath_of_injective f.injective hp.1, ?_⟩
  intro i j hi hj hij
  simp only [SimpleGraph.Walk.length_map] at hi hj
  simp only [walk_getVert_map] at hij
  exact hp.2 i j hi hj (f.map_rel_iff.mp hij)

/-- The vertices that use either of two specified colors. -/
def twoColorVerts (c : G.Coloring C) (a b : C) : Set V :=
  {v | c v = a ∨ c v = b}

/-- Connectivity in the subgraph induced by two colors. -/
def KempeConnected (c : G.Coloring C) (a b : C) (u v : V) : Prop :=
  ∃ (hu : u ∈ twoColorVerts c a b) (hv : v ∈ twoColorVerts c a b),
    (G.induce (twoColorVerts c a b)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

theorem KempeConnected.left_mem {c : G.Coloring C} {a b : C} {u v : V}
    (h : KempeConnected c a b u v) : u ∈ twoColorVerts c a b := h.choose

theorem KempeConnected.right_mem {c : G.Coloring C} {a b : C} {u v : V}
    (h : KempeConnected c a b u v) : v ∈ twoColorVerts c a b := h.choose_spec.choose

theorem KempeConnected.refl (c : G.Coloring C) (a b : C) {u : V}
    (hu : u ∈ twoColorVerts c a b) : KempeConnected c a b u u :=
  ⟨hu, hu, SimpleGraph.Reachable.rfl⟩

theorem KempeConnected.symm {c : G.Coloring C} {a b : C} {u v : V}
    (h : KempeConnected c a b u v) : KempeConnected c a b v u := by
  obtain ⟨hu, hv, h⟩ := h
  exact ⟨hv, hu, h.symm⟩

theorem KempeConnected.trans {c : G.Coloring C} {a b : C} {u v w : V}
    (huv : KempeConnected c a b u v) (hvw : KempeConnected c a b v w) :
    KempeConnected c a b u w := by
  obtain ⟨hu, hv, huv⟩ := huv
  obtain ⟨_, hw, hvw⟩ := hvw
  exact ⟨hu, hw, huv.trans hvw⟩

theorem KempeConnected.adj {c : G.Coloring C} {a b : C} {u v : V}
    (hu : u ∈ twoColorVerts c a b) (hv : v ∈ twoColorVerts c a b)
    (h : G.Adj u v) : KempeConnected c a b u v :=
  ⟨hu, hv, (show (G.induce (twoColorVerts c a b)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h).reachable⟩

/-- Swapping a palette pair on one of its components. -/
noncomputable def kempeSwap (c : G.Coloring C) (a b : C) (v : V) : G.Coloring C := by
  classical
  let S := {w | KempeConnected c a b v w}
  refine SimpleGraph.Coloring.mk (fun w => if w ∈ S then Equiv.swap a b (c w) else c w) ?_
  intro x y hxy
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simpa [hx, hy] using (Equiv.swap a b).injective.ne (c.valid hxy)
  · simp only [hx, hy, if_true, if_false]
    intro heq
    have hmem : y ∈ twoColorVerts c a b := by
      have hm := (show KempeConnected c a b v x from hx).right_mem
      rcases hm with hm | hm <;> simp [hm] at heq
      · exact Or.inr heq.symm
      · exact Or.inl heq.symm
    exact hy ((show KempeConnected c a b v x from hx).trans
      (KempeConnected.adj (show KempeConnected c a b v x from hx).right_mem hmem hxy))
  · simp only [hx, hy, if_true, if_false]
    intro heq
    have hmem : x ∈ twoColorVerts c a b := by
      have hm := (show KempeConnected c a b v y from hy).right_mem
      rcases hm with hm | hm <;> simp [hm] at heq
      · exact Or.inr heq
      · exact Or.inl heq
    exact hx ((show KempeConnected c a b v y from hy).trans
      (KempeConnected.adj (show KempeConnected c a b v y from hy).right_mem hmem hxy.symm))
  · simpa [hx, hy] using c.valid hxy

@[simp] theorem kempeSwap_of_connected [DecidableEq C] (c : G.Coloring C) (a b : C) (v w : V)
    (h : KempeConnected c a b v w) : kempeSwap c a b v w = Equiv.swap a b (c w) := by
  classical
  change (if KempeConnected c a b v w then
    @Equiv.swap C (Classical.typeDecidableEq C) a b (c w) else c w) = _
  simp only [h, if_true, Equiv.swap_apply_def]
  split_ifs <;> rfl

@[simp] theorem kempeSwap_of_not_connected (c : G.Coloring C) (a b : C) (v w : V)
    (h : ¬ KempeConnected c a b v w) : kempeSwap c a b v w = c w := by
  classical
  change (if KempeConnected c a b v w then Equiv.swap a b (c w) else c w) = _
  simp [h]

/-- The two colors alternate along every walk in their induced subgraph. -/
theorem even_twoColorWalk_iff (c : G.Coloring C) (a b : C)
    {u v : twoColorVerts c a b}
    (p : (G.induce (twoColorVerts c a b)).Walk u v) :
    Even p.length ↔ c u = c v := by
  classical
  let d : (G.induce (twoColorVerts c a b)).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun x => decide (c x = a)) (by
      intro x y hxy heq
      have he : c x = a ↔ c y = a := by simpa using heq
      apply c.valid hxy
      by_cases hx : c x = a
      · exact hx.trans (he.mp hx).symm
      · exact (x.property.resolve_left hx).trans
          (y.property.resolve_left (fun hy => hx (he.mpr hy))).symm)
  have hh := d.even_length_iff_congr p
  change Even p.length ↔ (decide (c u = a) = true ↔ decide (c v = a) = true) at hh
  simp only [decide_eq_true_eq] at hh
  rw [hh]
  constructor
  · intro he
    by_cases hu : c u = a
    · exact hu.trans (he.mp hu).symm
    · exact (u.property.resolve_left hu).trans
        (v.property.resolve_left (fun hv => hu (he.mpr hv))).symm
  · intro he
    rw [he]

/-- A local even-path condition, as in the definition of a harmonious part. -/
def EvenPathsOutside (G : SimpleGraph V) (S U : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ p : G.Walk u v,
    InducedWalk p → InteriorOutside p U → Even p.length

/-- Local parity implies that one part has only one color in each Kempe
component. The induction splits a shortest path whenever it returns to `S`.
Vertices in another part cannot occur: they would be adjacent to the two
differently colored endpoints. Thus the remaining path has interior outside
`U`, where the stated parity condition applies. -/
theorem kempe_sameColor_of_evenPathsOutside
    (c : G.Coloring C) (a b : C) (S U : Set V)
    (hcomplete : ∀ ⦃x y : V⦄, x ∈ S → y ∈ U → y ∉ S → G.Adj x y)
    (heven : EvenPathsOutside G S U)
    {u v : V} (huS : u ∈ S) (hvS : v ∈ S)
    (hconn : KempeConnected c a b u v) : c u = c v := by
  obtain ⟨hu, hv, hconn⟩ := hconn
  let H := G.induce (twoColorVerts c a b)
  have aux : ∀ n : ℕ, ∀ (x y : twoColorVerts c a b), H.dist x y = n →
      x.val ∈ S → y.val ∈ S → H.Reachable x y → c x = c y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y hn hxS hyS hr
      by_cases heq : c x = c y
      · exact heq
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      by_cases hint : ∃ t, 0 < t ∧ t < p.length ∧ (p.getVert t).val ∈ S
      · obtain ⟨t, ht0, htl, htS⟩ := hint
        have hleft : H.dist x (p.getVert t) < n := by
          have hh := H.dist_le (p.take t)
          rw [walk_length_take, Nat.min_eq_left htl.le] at hh
          omega
        have hright : H.dist (p.getVert t) y < n := by
          have hh := H.dist_le (p.drop t)
          rw [walk_length_drop] at hh
          omega
        exact (ih _ hleft x (p.getVert t) rfl hxS htS ⟨p.take t⟩).trans
          (ih _ hright (p.getVert t) y rfl htS hyS ⟨p.drop t⟩)
      · let q := p.map (SimpleGraph.Embedding.induce (twoColorVerts c a b)).toHom
        have hq : InducedWalk q :=
          (inducedWalk_of_length_eq_dist p hp).map
            (SimpleGraph.Embedding.induce (twoColorVerts c a b))
        have hout : InteriorOutside q U := by
          intro t ht0 htl htU
          have htl' : t < p.length := by simpa [q] using htl
          have htU' : (p.getVert t).val ∈ U := by simpa [q] using htU
          have htS : (p.getVert t).val ∉ S :=
            fun h => hint ⟨t, ht0, htl', h⟩
          have hcx := c.valid (hcomplete hxS htU' htS)
          have hcy := c.valid (hcomplete hyS htU' htS)
          rcases x.property with hx | hx <;>
            rcases y.property with hy | hy <;>
            rcases (p.getVert t).property with ht | ht <;>
            simp_all [twoColorVerts]
        have hpar := heven hxS hyS q hq hout
        have hpar' : Even p.length := by simpa [q] using hpar
        exact (even_twoColorWalk_iff c a b p).mp hpar'
  exact aux _ ⟨u, hu⟩ ⟨v, hv⟩ rfl huS hvS hconn

end TwoP3
