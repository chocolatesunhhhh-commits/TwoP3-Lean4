import TwoP3Formal.Harmonious
import TwoP3Formal.Compliance

/-!
# Binary parity and semi-harmonious color matching

The path-splitting theorem first promotes the local parity condition to
arbitrary two-color components. This is then used to normalize two exceptional
parts while preserving already fixed colors on the other parts.
-/

namespace TwoP3

open SimpleGraph

variable {V C I : Type*} {G : SimpleGraph V}

/-- On a set with two labels, local induced-path parity records whether the
labels of the endpoints agree. -/
def BinaryParity (G : SimpleGraph V) (S : Set V) (label : V → Bool) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ p : G.Walk u v,
    InducedWalk p → InteriorOutside p S → (Even p.length ↔ label u = label v)

private theorem bool_eq_iff_trans {a b c d e f : Bool}
    (h₁ : a = b ↔ d = e) (h₂ : b = c ↔ e = f) : a = c ↔ d = f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all

/-- Splitting shortest paths at successive vertices of the labelled set
propagates its local parity condition through the whole component. -/
theorem BinaryParity.color_eq_iff {S : Set V} {label : V → Bool}
    (hpar : BinaryParity G S label) (c : G.Coloring Bool)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hr : G.Reachable u v) :
    c u = c v ↔ label u = label v := by
  have aux : ∀ n : ℕ, ∀ x y, G.dist x y = n → x ∈ S → y ∈ S →
      G.Reachable x y → (c x = c y ↔ label x = label y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y hn hx hy hxy
      obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
      by_cases hint : ∃ t, 0 < t ∧ t < p.length ∧ p.getVert t ∈ S
      · obtain ⟨t, ht0, htl, htS⟩ := hint
        have hleft : G.dist x (p.getVert t) < n := by
          have hh := G.dist_le (p.take t)
          rw [walk_length_take, Nat.min_eq_left htl.le] at hh
          omega
        have hright : G.dist (p.getVert t) y < n := by
          have hh := G.dist_le (p.drop t)
          rw [walk_length_drop] at hh
          omega
        have hl := ih _ hleft x (p.getVert t) rfl hx htS ⟨p.take t⟩
        have hr := ih _ hright (p.getVert t) y rfl htS hy ⟨p.drop t⟩
        exact bool_eq_iff_trans hl hr
      · have hout : InteriorOutside p S := fun t ht0 htl htS => hint ⟨t, ht0, htl, htS⟩
        have heven : Even p.length ↔ c x = c y :=
          (c.even_length_iff_congr p).trans Bool.eq_iff_iff.symm
        exact heven.symm.trans (hpar hx hy p (inducedWalk_of_length_eq_dist p hp) hout)
  exact aux _ u v rfl hu hv hr

/-- The Boolean version of a proper coloring on two selected colors. -/
noncomputable def twoColorBool (c : G.Coloring C) (a b : C) :
    (G.induce (twoColorVerts c a b)).Coloring Bool := by
  classical
  refine SimpleGraph.Coloring.mk (fun x => decide (c x = a)) ?_
  intro x y hxy heq
  have he : c x = a ↔ c y = a := by simpa using heq
  apply c.valid hxy
  by_cases hx : c x = a
  · exact hx.trans (he.mp hx).symm
  · exact (x.property.resolve_left hx).trans
      (y.property.resolve_left (fun hy => hx (he.mpr hy))).symm

theorem twoColorBool_eq_iff (c : G.Coloring C) (a b : C)
    (u v : twoColorVerts c a b) : twoColorBool c a b u = twoColorBool c a b v ↔ c u = c v := by
  classical
  change decide (c u = a) = decide (c v = a) ↔ _
  rw [decide_eq_decide]
  constructor
  · intro he
    by_cases hu : c u = a
    · exact hu.trans (he.mp hu).symm
    · exact (u.property.resolve_left hu).trans
        (v.property.resolve_left (fun hv => hu (he.mpr hv))).symm
  · intro he
    rw [he]

/-- Normalize a two-labelled set while keeping an adjacent fixed set
unchanged. The two target colors must be absent from that fixed set.
The local parity hypothesis is only about paths whose interiors avoid both
sets. This is the exceptional-pair recoloring step of Lemma 2.3. -/
theorem normalize_binary_parts [Finite V] [Finite C]
    (S F : Set V) (label : V → Bool) (target : Bool ↪ C)
    (hcomplete : ∀ ⦃x y : V⦄, x ∈ S → y ∈ F → G.Adj x y)
    (hpar : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ p : G.Walk u v,
      InducedWalk p → InteriorOutside p (S ∪ F) → (Even p.length ↔ label u = label v))
    (c₀ : G.Coloring C)
    (hfresh : ∀ w, w ∈ F → ∀ t, c₀ w ≠ target t) :
    ∃ c : G.Coloring C, (∀ w, w ∈ F → c w = c₀ w) ∧
      ∀ v, v ∈ S → c v = target (label v) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype C := Fintype.ofFinite C
  let Good := {c : G.Coloring C // ∀ w, w ∈ F → c w = c₀ w}
  letI : Nonempty Good := ⟨⟨c₀, fun _ _ => rfl⟩⟩
  let compliant (c : G.Coloring C) := Finset.univ.filter
    (fun v => v ∈ S ∧ c v = target (label v))
  have hmem (c : G.Coloring C) (v : V) : v ∈ compliant c ↔
      v ∈ S ∧ c v = target (label v) := by simp [compliant]
  obtain ⟨best, hbest⟩ := Finite.exists_max (fun d : Good => (compliant d.val).card)
  let c := best.val
  refine ⟨c, best.property, ?_⟩
  intro v hv
  by_contra hbad
  let a := target (label v)
  let b := c v
  have havoid : ∀ w, w ∈ F → w ∉ twoColorVerts c a b := by
    intro w hw htwo
    rcases htwo with ha | hb
    · exact hfresh w hw (label v) ((best.property w hw).symm.trans ha)
    · exact c.valid (hcomplete hv hw) hb.symm
  let H := G.induce (twoColorVerts c a b)
  let S' : Set (twoColorVerts c a b) := {x | x.val ∈ S}
  let label' : twoColorVerts c a b → Bool := fun x => label x.val
  have hbinary : BinaryParity H S' label' := by
    intro x y hx hy p hp hout
    let q := p.map (SimpleGraph.Embedding.induce (twoColorVerts c a b)).toHom
    have hq : InducedWalk q := hp.map (SimpleGraph.Embedding.induce (twoColorVerts c a b))
    have hqout : InteriorOutside q (S ∪ F) := by
      intro t ht0 htl htSF
      have htl' : t < p.length := by simpa [q] using htl
      have hh : (p.getVert t).val ∈ S ∪ F := by simpa [q] using htSF
      rcases hh with hs | hf
      · exact hout t ht0 htl' hs
      · exact havoid _ hf (p.getVert t).property
    have hh := hpar hx hy q hq hqout
    simpa [q, label'] using hh
  have hno : ∀ u, u ∈ compliant c → ¬ KempeConnected c a b v u := by
    intro u hu hconn
    obtain ⟨huS, huc⟩ := (hmem c u).mp hu
    obtain ⟨hv2, hu2, hreach⟩ := hconn
    have hrel : c v = c u ↔ label v = label u :=
      (twoColorBool_eq_iff c a b ⟨v, hv2⟩ ⟨u, hu2⟩).symm.trans
        (hbinary.color_eq_iff (twoColorBool c a b) hv huS hreach)
    rcases hu2 with hua | hub
    · have hlabels : label u = label v := target.injective (huc.symm.trans hua)
      exact hbad (((hrel.mpr hlabels.symm).trans huc).trans (congrArg target hlabels))
    · have hlabels := hrel.mp hub.symm
      exact hbad ((hub.symm.trans huc).trans (congrArg target hlabels.symm))
  let c' := kempeSwap c a b v
  have hfixed : ∀ w, w ∈ F → c' w = c₀ w := by
    intro w hw
    have hn : ¬ KempeConnected c a b v w := fun h => havoid w hw h.right_mem
    exact (kempeSwap_of_not_connected c a b v w hn).trans (best.property w hw)
  have hsub : compliant c ⊆ compliant c' := by
    intro u hu
    obtain ⟨huS, huc⟩ := (hmem c u).mp hu
    exact (hmem c' u).mpr ⟨huS,
      (kempeSwap_of_not_connected c a b v u (hno u hu)).trans huc⟩
  have hvnew : v ∈ compliant c' := by
    apply (hmem c' v).mpr
    refine ⟨hv, ?_⟩
    change kempeSwap c a b v v = target (label v)
    rw [kempeSwap_of_connected c a b v v
      (KempeConnected.refl c a b (Or.inr rfl))]
    exact Equiv.swap_apply_right a b
  have hvold : v ∉ compliant c := fun h => hbad ((hmem c v).mp h).2
  have hstrict : compliant c ⊂ compliant c' :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hvold (heq ▸ hvnew)⟩
  exact (not_lt_of_ge (hbest ⟨c', hfixed⟩)) (Finset.card_lt_card hstrict)

/-- All pairs of distinct parts are complete. -/
def CompleteParts (G : SimpleGraph V) (X : I → Set V) : Prop :=
  ∀ ⦃i j : I⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X j → G.Adj u v

/-- The only pair allowed to be noncomplete is the specified pair. -/
def CompleteExceptPair (G : SimpleGraph V) (X : I → Set V) (a b : I) : Prop :=
  ∀ ⦃i j : I⦄, i ≠ j → ((i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b)) →
    ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X j → G.Adj u v

/-- The manuscript's semi-harmonious definition, including nonempty and
disjoint parts, one possibly noncomplete pair, and the exact local parity
condition for induced paths with interior outside their union. -/
structure SemiHarmoniousPartition (G : SimpleGraph V) (X : I → Set V) : Prop where
  nonempty : ∀ i, (X i).Nonempty
  disjoint : Pairwise (fun i j => Disjoint (X i) (X j))
  parity : ∀ i j, ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X j → ∀ p : G.Walk u v,
    InducedWalk p → InteriorOutside p (⋃ k, X k) → (Even p.length ↔ i = j)
  almost_complete : CompleteParts G X ∨ ∃ a b, a ≠ b ∧ CompleteExceptPair G X a b

variable {X : I → Set V}

theorem SemiHarmoniousPartition.index_eq (hX : SemiHarmoniousPartition G X)
    {i j : I} {v : V} (hi : v ∈ X i) (hj : v ∈ X j) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (hX.disjoint hij) hi hj

theorem SemiHarmoniousPartition.toHarmonious (hX : SemiHarmoniousPartition G X)
    (hcomplete : CompleteParts G X) : HarmoniousPartition G X :=
  ⟨hX.nonempty, hcomplete, fun i _ _ hu hv p hp hout =>
    (hX.parity i i hu hv p hp hout).mpr rfl⟩

theorem InducedWalk.length_eq_one_of_adj {u v : V} {p : G.Walk u v}
    (hp : InducedWalk p) (h : G.Adj u v) : p.length = 1 := by
  have hh := hp.2 0 p.length (Nat.zero_le _) le_rfl (by simpa using h)
  omega

/-- Every harmonious partition is semi-harmonious. -/
theorem HarmoniousPartition.toSemiHarmonious (hX : HarmoniousPartition G X) :
    SemiHarmoniousPartition G X := by
  refine ⟨hX.nonempty, hX.disjoint, ?_, Or.inl hX.complete⟩
  intro i j u v hu hv p hp hout
  by_cases hij : i = j
  · subst j
    exact ⟨fun _ => rfl, fun _ => hX.even i hu hv p hp hout⟩
  · have hl := hp.length_eq_one_of_adj (hX.complete hij hu hv)
    simp [hl, hij]

theorem SemiHarmoniousPartition.induce (hX : SemiHarmoniousPartition G X) (A : Set V)
    (hsub : ∀ i, X i ⊆ A) : SemiHarmoniousPartition (G.induce A) (inducedParts X A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨v, hv⟩ := hX.nonempty i
    exact ⟨⟨v, hsub i hv⟩, hv⟩
  · intro i j hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (hX.index_eq hi hj))
  · intro i j u v hu hv p hp hout
    let q := p.map (SimpleGraph.Embedding.induce A).toHom
    have hqout : InteriorOutside q (⋃ k, X k) := by
      intro t ht hl hm
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm
      have hm' : p.getVert t ∈ ⋃ k, inducedParts X A k := by
        apply Set.mem_iUnion.mpr
        refine ⟨k, ?_⟩
        simpa [q, inducedParts] using hk
      exact hout t ht (by simpa [q] using hl) hm'
    have hh := hX.parity i j hu hv q (hp.map (SimpleGraph.Embedding.induce A)) hqout
    simpa [q] using hh
  · rcases hX.almost_complete with hc | ⟨a, b, hab, hc⟩
    · exact Or.inl (fun {_ _} hij {_ _} hu hv => hc hij hu hv)
    · exact Or.inr ⟨a, b, hab, fun {_ _} hij hex {_ _} hu hv => hc hij hex hu hv⟩

/-- Indices other than the two possibly noncomplete parts. -/
abbrev RegularIndex (a b : I) := {i : I // i ≠ a ∧ i ≠ b}

def regularParts (X : I → Set V) (a b : I) : RegularIndex a b → Set V :=
  fun i => X i.val

/-- Removing the exceptional pair leaves a harmonious family. An internal
vertex from either removed part is adjacent to both endpoints, forcing a
chordless path to have length two. -/
theorem SemiHarmoniousPartition.regular_harmonious (hX : SemiHarmoniousPartition G X)
    {a b : I} (hc : CompleteExceptPair G X a b) :
    HarmoniousPartition G (regularParts X a b) := by
  refine ⟨fun i => hX.nonempty i.val, ?_, ?_⟩
  · intro i j hij u v hu hv
    exact hc (fun h => hij (Subtype.ext h)) (Or.inl i.property) hu hv
  · intro i u v hu hv p hp hout
    by_cases hfull : InteriorOutside p (⋃ j, X j)
    · exact (hX.parity i.val i.val hu hv p hp hfull).mpr rfl
    · unfold InteriorOutside at hfull
      push_neg at hfull
      obtain ⟨t, ht0, htl, htX⟩ := hfull
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp htX
      have hij : i.val ≠ j := by
        intro hij
        have hmem : p.getVert t ∈ regularParts X a b i := by
          change p.getVert t ∈ X i.val
          exact hij.symm ▸ hj
        exact hout t ht0 htl (Set.mem_iUnion.mpr ⟨i, hmem⟩)
      have hadj0 := hc hij (Or.inl i.property) hu hj
      have hadjn := (hc hij (Or.inl i.property) hv hj).symm
      have hfirst := hp.2 0 t (Nat.zero_le _) htl.le (by simpa using hadj0)
      have hlast := hp.2 t p.length htl.le le_rfl (by simpa using hadjn)
      have hl : p.length = 2 := by omega
      simp [hl]

theorem exceptional_union_regular (X : I → Set V) (a b : I) :
    (X a ∪ X b) ∪ (⋃ r : RegularIndex a b, regularParts X a b r) = ⋃ i, X i := by
  classical
  ext v
  constructor
  · rintro ((ha | hb) | hr)
    · exact Set.mem_iUnion.mpr ⟨a, ha⟩
    · exact Set.mem_iUnion.mpr ⟨b, hb⟩
    · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hr
      exact Set.mem_iUnion.mpr ⟨r.val, hr⟩
  · intro hv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    by_cases ha : i = a
    · exact Or.inl (Or.inl (ha ▸ hi))
    by_cases hb : i = b
    · exact Or.inl (Or.inr (hb ▸ hi))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, ha, hb⟩, hi⟩)

theorem CompleteExceptPair.induce {a b : I} (hc : CompleteExceptPair G X a b) (A : Set V) :
    CompleteExceptPair (G.induce A) (inducedParts X A) a b := by
  intro i j hij hex u v hu hv
  exact hc hij hex hu hv

/-- Once the regular parts have fixed colors, every exceptional vertex uses
a color outside that fixed palette. -/
theorem SemiHarmoniousPartition.exceptional_color_not_regular
    (hX : SemiHarmoniousPartition G X) {a b : I} (hc : CompleteExceptPair G X a b)
    (fixed : RegularIndex a b ↪ C) (c : G.Coloring C)
    (hfixed : ∀ r v, v ∈ regularParts X a b r → c v = fixed r)
    {v : V} (hv : v ∈ X a ∪ X b) : c v ∉ Set.range fixed := by
  rintro ⟨r, hr⟩
  obtain ⟨w, hw⟩ := hX.nonempty r.val
  have hadj : G.Adj v w := by
    rcases hv with ha | hb
    · exact hc (Ne.symm r.property.1) (Or.inr r.property) ha hw
    · exact hc (Ne.symm r.property.2) (Or.inr r.property) hb hw
  exact c.valid hadj ((hfixed r w hw).trans hr).symm

/-- Normalize the two exceptional parts to any two distinct colors left
outside the regular palette, preserving every regular part color. -/
theorem SemiHarmoniousPartition.normalize_exceptional [Finite V] [Finite C]
    (hX : SemiHarmoniousPartition G X) {a b : I} (hab : a ≠ b)
    (hc : CompleteExceptPair G X a b)
    (fixed : RegularIndex a b ↪ C) (c₀ : G.Coloring C)
    (hfixed : ∀ r v, v ∈ regularParts X a b r → c₀ v = fixed r)
    (target : Bool ↪ C) (htarget : ∀ t, target t ∉ Set.range fixed) :
    ∃ c : G.Coloring C,
      (∀ r v, v ∈ regularParts X a b r → c v = fixed r) ∧
      (∀ v, v ∈ X a → c v = target false) ∧
      (∀ v, v ∈ X b → c v = target true) := by
  classical
  let S := X a ∪ X b
  let F := ⋃ r : RegularIndex a b, regularParts X a b r
  let label : V → Bool := fun v => decide (v ∈ X b)
  have hlabelA {v : V} (hv : v ∈ X a) : label v = false := by
    have hn : v ∉ X b := fun h => hab (hX.index_eq hv h)
    simp [label, hn]
  have hlabelB {v : V} (hv : v ∈ X b) : label v = true := by simp [label, hv]
  have hcomplete : ∀ ⦃x y : V⦄, x ∈ S → y ∈ F → G.Adj x y := by
    intro x y hx hy
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hy
    rcases hx with ha | hb
    · exact hc (Ne.symm r.property.1) (Or.inr r.property) ha hr
    · exact hc (Ne.symm r.property.2) (Or.inr r.property) hb hr
  have hpar : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ p : G.Walk u v,
      InducedWalk p → InteriorOutside p (S ∪ F) → (Even p.length ↔ label u = label v) := by
    intro u v hu hv p hp hout
    have hout' : InteriorOutside p (⋃ i, X i) := by
      change InteriorOutside p ((X a ∪ X b) ∪ ⋃ r : RegularIndex a b, regularParts X a b r) at hout
      rwa [exceptional_union_regular] at hout
    rcases hu with hua | hub <;> rcases hv with hva | hvb
    · simpa [hlabelA hua, hlabelA hva] using hX.parity a a hua hva p hp hout'
    · simpa [hlabelA hua, hlabelB hvb, hab] using hX.parity a b hua hvb p hp hout'
    · simpa [hlabelB hub, hlabelA hva, hab.symm] using hX.parity b a hub hva p hp hout'
    · simpa [hlabelB hub, hlabelB hvb] using hX.parity b b hub hvb p hp hout'
  have hfresh : ∀ w, w ∈ F → ∀ t, c₀ w ≠ target t := by
    intro w hw t heq
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hw
    exact htarget t ⟨r, (hfixed r w hr).symm.trans heq⟩
  obtain ⟨c, hF, hS⟩ := normalize_binary_parts S F label target hcomplete hpar c₀ hfresh
  refine ⟨c, ?_, ?_, ?_⟩
  · intro r v hv
    exact (hF v (Set.mem_iUnion.mpr ⟨r, hv⟩)).trans (hfixed r v hv)
  · intro v hv
    simpa [hlabelA hv] using hS v (Or.inl hv)
  · intro v hv
    simpa [hlabelB hv] using hS v (Or.inr hv)

/-- Color matching across a semi-harmonious cutset. After the regular parts
have been normalized, a subsingleton remaining palette forces the two
exceptional parts to agree automatically. This includes the `k = m - 1`
boundary case. If two colors remain, the preceding Kempe theorem normalizes
the exceptional pair to those colors on both sides. -/
theorem SemiHarmoniousPartition.compatible_side_colorings [Finite V]
    (hX : SemiHarmoniousPartition G X) {A B : Set V}
    (hcut : A ∩ B = ⋃ i, X i) {k : ℕ}
    (hA : (G.induce A).Colorable k) (hB : (G.induce B).Colorable k) :
    ∃ (cA : (G.induce A).Coloring (Fin k)) (cB : (G.induce B).Coloring (Fin k)),
      CompatibleSideColorings cA cB := by
  classical
  rcases hX.almost_complete with hcomplete | ⟨a, b, hab, hcomplete⟩
  · exact (hX.toHarmonious hcomplete).compatible_side_colorings hcut hA hB
  have hsubA : ∀ i, X i ⊆ A := by
    intro i v hv
    have hh : v ∈ A ∩ B := hcut.symm ▸ Set.mem_iUnion.mpr ⟨i, hv⟩
    exact hh.1
  have hsubB : ∀ i, X i ⊆ B := by
    intro i v hv
    have hh : v ∈ A ∩ B := hcut.symm ▸ Set.mem_iUnion.mpr ⟨i, hv⟩
    exact hh.2
  have hXA := hX.induce A hsubA
  have hXB := hX.induce B hsubB
  have hregA := hXA.regular_harmonious (hcomplete.induce A)
  have hregB := hXB.regular_harmonious (hcomplete.induce B)
  obtain ⟨cA₀⟩ := hA
  obtain ⟨cB₀⟩ := hB
  let fixed := hregA.labels cA₀
  obtain ⟨cA, hcA⟩ := hregA.exists_coloring_for_labels fixed cA₀
  obtain ⟨cB, hcB⟩ := hregB.exists_coloring_for_labels fixed cB₀
  have hnotA : ∀ v : A, v.val ∈ X a ∪ X b → cA v ∉ Set.range fixed := by
    intro v hv
    exact hXA.exceptional_color_not_regular (hcomplete.induce A) fixed cA hcA hv
  have hnotB : ∀ v : B, v.val ∈ X a ∪ X b → cB v ∉ Set.range fixed := by
    intro v hv
    exact hXB.exceptional_color_not_regular (hcomplete.induce B) fixed cB hcB hv
  let Remaining := {z : Fin k // z ∉ Set.range fixed}
  by_cases hremaining : Subsingleton Remaining
  · refine ⟨cA, cB, ?_⟩
    intro v hvA hvB
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show v ∈ ⋃ i, X i from hcut ▸ ⟨hvA, hvB⟩)
    by_cases hex : i = a ∨ i = b
    · have hvS : v ∈ X a ∪ X b := by
        rcases hex with ha | hb
        · exact Or.inl (ha ▸ hi)
        · exact Or.inr (hb ▸ hi)
      exact congrArg Subtype.val (hremaining.elim
        (⟨cA ⟨v, hvA⟩, hnotA ⟨v, hvA⟩ hvS⟩ : Remaining)
        (⟨cB ⟨v, hvB⟩, hnotB ⟨v, hvB⟩ hvS⟩ : Remaining))
    · have hr : i ≠ a ∧ i ≠ b := not_or.mp hex
      exact (hcA ⟨i, hr⟩ ⟨v, hvA⟩ hi).trans (hcB ⟨i, hr⟩ ⟨v, hvB⟩ hi).symm
  · letI : Nontrivial Remaining := not_subsingleton_iff_nontrivial.mp hremaining
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Remaining
    let target₀ : Bool ↪ Remaining :=
      { toFun := fun t => if t then y else x
        inj' := by
          intro s t h
          cases s <;> cases t <;> simp_all }
    let target : Bool ↪ Fin k :=
      { toFun := fun t => (target₀ t).val
        inj' := fun _ _ h => target₀.injective (Subtype.ext h) }
    have htarget : ∀ t, target t ∉ Set.range fixed := fun t => (target₀ t).property
    obtain ⟨dA, hdAr, hdAa, hdAb⟩ :=
      hXA.normalize_exceptional hab (hcomplete.induce A) fixed cA hcA target htarget
    obtain ⟨dB, hdBr, hdBa, hdBb⟩ :=
      hXB.normalize_exceptional hab (hcomplete.induce B) fixed cB hcB target htarget
    refine ⟨dA, dB, ?_⟩
    intro v hvA hvB
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show v ∈ ⋃ i, X i from hcut ▸ ⟨hvA, hvB⟩)
    by_cases ha : i = a
    · subst i
      exact (hdAa ⟨v, hvA⟩ hi).trans (hdBa ⟨v, hvB⟩ hi).symm
    by_cases hb : i = b
    · subst i
      exact (hdAb ⟨v, hvA⟩ hi).trans (hdBb ⟨v, hvB⟩ hi).symm
    · exact (hdAr ⟨i, ha, hb⟩ ⟨v, hvA⟩ hi).trans
        (hdBr ⟨i, ha, hb⟩ ⟨v, hvB⟩ hi).symm

/-- Lemma 2.3, including every finite palette size and an empty cutset. -/
theorem SemiHarmoniousPartition.colorable_of_sides [Finite V]
    (hX : SemiHarmoniousPartition G X) {A B : Set V}
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G A B)
    (hcut : A ∩ B = ⋃ i, X i) {k : ℕ}
    (hA : (G.induce A).Colorable k) (hB : (G.induce B).Colorable k) : G.Colorable k := by
  obtain ⟨cA, cB, hc⟩ := hX.compatible_side_colorings hcut hA hB
  exact colorable_of_compatible_side_colorings hcover hsep cA cB hc

/-- Every semi-harmonious cutset has the chromatic maximum property. -/
theorem SemiHarmoniousPartition.chromaticNumber_eq_max [Finite V]
    (hX : SemiHarmoniousPartition G X) {A B : Set V}
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides G A B)
    (hcut : A ∩ B = ⋃ i, X i) :
    G.chromaticNumber = max (G.induce A).chromaticNumber (G.induce B).chromaticNumber := by
  apply (chromaticNumber_eq_max_iff_compatible_side_colorings hcover hsep).mpr
  apply hX.compatible_side_colorings hcut
  · apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
    rw [separationPaletteSize_coe]
    exact le_max_left _ _
  · apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
    rw [separationPaletteSize_coe]
    exact le_max_right _ _

/-- The chromatic theorem gives an actual compliant separation, with its
nonempty exclusive sides. -/
def CompliantSeparation.ofSemiHarmonious {F : FinGraph} {X : I → Set (Fin F.order)}
    (hX : SemiHarmoniousPartition F.graph X) (A B : Set (Fin F.order))
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides F.graph A B)
    (hcut : A ∩ B = ⋃ i, X i)
    (hleft : (A \ B).Nonempty) (hright : (B \ A).Nonempty) : CompliantSeparation F where
  leftVerts := A
  rightVerts := B
  cover := hcover
  separated := hsep
  left_exclusive_nonempty := hleft
  right_exclusive_nonempty := hright
  chromatic_eq := hX.chromaticNumber_eq_max hcover hsep hcut

/-- The harmonious case of the same construction. -/
def CompliantSeparation.ofHarmonious {F : FinGraph} {X : I → Set (Fin F.order)}
    (hX : HarmoniousPartition F.graph X) (A B : Set (Fin F.order))
    (hcover : ∀ v, v ∈ A ∨ v ∈ B) (hsep : SeparatedSides F.graph A B)
    (hcut : A ∩ B = ⋃ i, X i)
    (hleft : (A \ B).Nonempty) (hright : (B \ A).Nonempty) : CompliantSeparation F :=
  .ofSemiHarmonious hX.toSemiHarmonious A B hcover hsep hcut hleft hright

end TwoP3
