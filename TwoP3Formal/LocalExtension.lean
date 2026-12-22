import TwoP3Formal.Kempe

/-! Local boundary recoloring in Section 6. All path hypotheses concern one
component with its own neighborhood; no global Kempe confinement is assumed. -/

namespace TwoP3
open SimpleGraph

variable {V C : Type*} {G : SimpleGraph V}

/-- The exact two conclusions used from manuscript Lemma 6.4. -/
def BlockedEvenPaths (G : SimpleGraph V) (S A U P : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ S → y ∈ A → ∀ p : G.Walk x y,
    InducedWalk p → InteriorOutside p U →
    Even p.length ∧ ∃ n, n ≤ p.length ∧ p.getVert n ∈ P

/-- A two-color component through a wrongly colored boundary vertex meets
the boundary only in its own part, with the same wrong color. -/
theorem kempe_boundary_control
    (c : G.Coloring C) (m t : C) (S A U P : Set V)
    (hpalette : ∀ v ∈ U, v ∈ twoColorVerts c m t → v ∈ S ∪ A)
    (heven : EvenPathsOutside G S U)
    (hblocked : BlockedEvenPaths G S A U P)
    (hcomplete : ∀ p ∈ P, ∀ a ∈ A, G.Adj p a)
    (ht : ∃ a ∈ A, c a = t)
    {x y : V} (hx : x ∈ S) (hxm : c x = m) (hy : y ∈ U)
    (hconn : KempeConnected c m t x y) : y ∈ S ∧ c y = m := by
  obtain ⟨hxpal, hypal, hconn⟩ := hconn
  let H := G.induce (twoColorVerts c m t)
  have aux : ∀ n : ℕ, ∀ (u v : twoColorVerts c m t), H.dist u v = n →
      u.val ∈ S → c u = m → v.val ∈ S ∪ A →
      H.Reachable u v → v.val ∈ S ∧ c v = m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u v hn hu hum hv hr
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      by_cases hint : ∃ k, 0 < k ∧ k < p.length ∧ (p.getVert k).val ∈ S ∪ A
      · obtain ⟨k, hk0, hkl, hkv⟩ := hint
        have hl : H.dist u (p.getVert k) < n := by
          have hh := H.dist_le (p.take k)
          rw [walk_length_take, Nat.min_eq_left hkl.le] at hh
          omega
        have hr' : H.dist (p.getVert k) v < n := by
          have hh := H.dist_le (p.drop k)
          rw [walk_length_drop] at hh
          omega
        have hk := ih _ hl u (p.getVert k) rfl hu hum hkv ⟨p.take k⟩
        exact ih _ hr' (p.getVert k) v rfl hk.1 hk.2 hv ⟨p.drop k⟩
      · let q := p.map (SimpleGraph.Embedding.induce (twoColorVerts c m t)).toHom
        have hq : InducedWalk q :=
          (inducedWalk_of_length_eq_dist p hp).map
            (SimpleGraph.Embedding.induce (twoColorVerts c m t))
        have hout : InteriorOutside q U := by
          intro k hk0 hkl hkU
          have hkl' : k < p.length := by simpa [q] using hkl
          have hkU' : (p.getVert k).val ∈ U := by simpa [q] using hkU
          exact hint ⟨k, hk0, hkl', hpalette _ hkU' (p.getVert k).property⟩
        rcases hv with hvS | hvA
        · have he := heven hu hvS q hq hout
          have he' : Even p.length := by simpa [q] using he
          exact ⟨hvS, ((even_twoColorWalk_iff c m t p).mp he').symm.trans hum⟩
        · obtain ⟨he, k, hkl, hkP⟩ := hblocked hu hvA q hq hout
          have he' : Even p.length := by simpa [q] using he
          have hvm : c v = m := ((even_twoColorWalk_iff c m t p).mp he').symm.trans hum
          have hkP' : (p.getVert k).val ∈ P := by simpa [q] using hkP
          obtain ⟨a, ha, hat⟩ := ht
          have hpm := c.valid (hcomplete _ hkP' v.val hvA)
          have hpt := c.valid (hcomplete _ hkP' a ha)
          rcases (p.getVert k).property with hkm | hkt
          · exact False.elim (hpm (hkm.trans hvm.symm))
          · exact False.elim (hpt (hkt.trans hat.symm))
  exact aux _ ⟨x, hxpal⟩ ⟨y, hypal⟩ rfl hx hxm (hpalette y hy hypal) hconn

/-- One boundary part can be assigned its prescribed color while every
other boundary vertex keeps its color. The hypotheses are all explicit
adjacency and induced-path conditions, not a coloring-extension assumption. -/
theorem recolor_boundary_part [Finite V] [Finite C]
    (c₀ : G.Coloring C) (t : C) (S A U P : Set V)
    (hSU : S ⊆ U) (hAU : A ⊆ U) (hSA : Disjoint S A)
    (hrest : ∀ x ∈ S, ∀ y ∈ U, y ∉ S ∪ A → G.Adj x y)
    (heven : EvenPathsOutside G S U)
    (hblocked : BlockedEvenPaths G S A U P)
    (hcomplete : ∀ p ∈ P, ∀ a ∈ A, G.Adj p a)
    (ht : ∃ a ∈ A, c₀ a = t)
    (hno_t : ∀ y ∈ U, y ∉ S ∪ A → c₀ y ≠ t) :
    ∃ c : G.Coloring C, (∀ y ∈ U, y ∉ S → c y = c₀ y) ∧
      ∀ x ∈ S, c x = t := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype C := Fintype.ofFinite C
  let Fixed := {c : G.Coloring C // ∀ y ∈ U, y ∉ S → c y = c₀ y}
  letI : Nonempty Fixed := ⟨⟨c₀, fun _ _ _ => rfl⟩⟩
  let good (c : G.Coloring C) := Finset.univ.filter (fun x => x ∈ S ∧ c x = t)
  obtain ⟨best, hbest⟩ := Finite.exists_max (fun c : Fixed => (good c.val).card)
  let c := best.val
  have hfixed : ∀ y ∈ U, y ∉ S → c y = c₀ y := best.property
  refine ⟨c, hfixed, ?_⟩
  intro x hx
  by_contra hbad
  let m := c x
  have hpalette : ∀ y ∈ U, y ∈ twoColorVerts c m t → y ∈ S ∪ A := by
    intro y hy hp
    by_contra hyout
    have hyS : y ∉ S := fun h => hyout (Or.inl h)
    rcases hp with hym | hyt
    · exact c.valid (hrest x hx y hy hyout) hym.symm
    · exact hno_t y hy hyout ((hfixed y hy hyS).symm.trans hyt)
  have ht' : ∃ a ∈ A, c a = t := by
    obtain ⟨a, ha, hat⟩ := ht
    exact ⟨a, ha, (hfixed a (hAU ha)
      (fun haS => Set.disjoint_left.mp hSA haS ha)).trans hat⟩
  have hcontrol : ∀ y ∈ U, KempeConnected c m t x y → y ∈ S ∧ c y = m := by
    intro y hy hconn
    exact kempe_boundary_control c m t S A U P hpalette heven hblocked
      hcomplete ht' hx rfl hy hconn
  let c' := kempeSwap c m t x
  have hfixed' : ∀ y ∈ U, y ∉ S → c' y = c₀ y := by
    intro y hy hnS
    have hn : ¬KempeConnected c m t x y := fun h => hnS (hcontrol y hy h).1
    exact (kempeSwap_of_not_connected c m t x y hn).trans (hfixed y hy hnS)
  have hsub : good c ⊆ good c' := by
    intro y hy
    obtain ⟨hyS, hyt⟩ := (Finset.mem_filter.mp hy).2
    have hn : ¬KempeConnected c m t x y := by
      intro h
      have hym := (hcontrol y (hSU hyS) h).2
      exact hbad (hym.symm.trans hyt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyS,
      (kempeSwap_of_not_connected c m t x y hn).trans hyt⟩
  have hxnew : x ∈ good c' := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ x, hx, ?_⟩
    change kempeSwap c m t x x = t
    rw [kempeSwap_of_connected c m t x x
      (KempeConnected.refl c m t (Or.inl rfl))]
    exact Equiv.swap_apply_left m t
  have hxold : x ∉ good c := by
    intro h
    exact hbad (Finset.mem_filter.mp h).2.2
  have hstrict : good c ⊂ good c' :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hxold (heq ▸ hxnew)⟩
  exact (not_lt_of_ge (hbest ⟨c', hfixed'⟩)) (Finset.card_lt_card hstrict)

/-- Structural data for one boundary part. No coloring occurs in this
structure; its fields are the conclusions of the preceding graph lemmas. -/
structure BoundaryPartData (G : SimpleGraph V) (U S A P : Set V) : Prop where
  part_subset : S ⊆ U
  opposite_subset : A ⊆ U
  disjoint : Disjoint S A
  complete_rest : ∀ x ∈ S, ∀ y ∈ U, y ∉ S ∪ A → G.Adj x y
  even : EvenPathsOutside G S U
  blocked : BlockedEvenPaths G S A U P
  complete_opposite : ∀ p ∈ P, ∀ a ∈ A, G.Adj p a

theorem BoundaryPartData.recolor [Finite V] [Finite C]
    {U S A P : Set V} (h : BoundaryPartData G U S A P)
    (c₀ : G.Coloring C) (t : C)
    (ht : ∃ a ∈ A, c₀ a = t)
    (hno_t : ∀ y ∈ U, y ∉ S ∪ A → c₀ y ≠ t) :
    ∃ c : G.Coloring C, (∀ y ∈ U, y ∉ S → c y = c₀ y) ∧
      ∀ x ∈ S, c x = t :=
  recolor_boundary_part c₀ t S A U P h.part_subset h.opposite_subset
    h.disjoint h.complete_rest h.even h.blocked h.complete_opposite ht hno_t

/-- The two-part case of the local extension. First recolor `S`, then `T`.
The conclusion fixes the prescribed colors, rather than merely listing
possible sequences of swaps. Empty parts are allowed. -/
theorem extend_two_parts_in_order [Finite V] [Finite C]
    (c₀ : G.Coloring C) (t u : C) (htu : t ≠ u)
    (U Z S T A B P Q : Set V)
    (hcover : ∀ y ∈ U, y ∈ Z ∨ y ∈ S ∨ y ∈ T)
    (hZU : Z ⊆ U) (hZS : Disjoint Z S) (hZT : Disjoint Z T)
    (hST : Disjoint S T) (hAZ : A ⊆ Z) (hBZ : B ⊆ Z)
    (hS : BoundaryPartData G U S A P)
    (hT : BoundaryPartData G U T B Q)
    (ht : ∃ a ∈ A, c₀ a = t) (hu : ∃ b ∈ B, c₀ b = u)
    (hZt : ∀ y ∈ Z, y ∉ A → c₀ y ≠ t)
    (hZu : ∀ y ∈ Z, y ∉ B → c₀ y ≠ u)
    (hstart : ∀ y ∈ T, c₀ y ≠ t) :
    ∃ c : G.Coloring C, (∀ y ∈ Z, c y = c₀ y) ∧
      (∀ y ∈ S, c y = t) ∧ (∀ y ∈ T, c y = u) := by
  have hno_t : ∀ y ∈ U, y ∉ S ∪ A → c₀ y ≠ t := by
    intro y hy hout
    rcases hcover y hy with hz | hs | ht'
    · exact hZt y hz (fun ha => hout (Or.inr ha))
    · exact False.elim (hout (Or.inl hs))
    · exact hstart y ht'
  obtain ⟨c₁, hfix₁, hmono₁⟩ := hS.recolor c₀ t ht hno_t
  have hfixZ₁ : ∀ y ∈ Z, c₁ y = c₀ y := by
    intro y hy
    exact hfix₁ y (hZU hy) (fun hs => Set.disjoint_left.mp hZS hy hs)
  have hu₁ : ∃ b ∈ B, c₁ b = u := by
    obtain ⟨b, hb, hbu⟩ := hu
    exact ⟨b, hb, (hfixZ₁ b (hBZ hb)).trans hbu⟩
  have hno_u : ∀ y ∈ U, y ∉ T ∪ B → c₁ y ≠ u := by
    intro y hy hout
    rcases hcover y hy with hz | hs | ht'
    · rw [hfixZ₁ y hz]
      exact hZu y hz (fun hb => hout (Or.inr hb))
    · rw [hmono₁ y hs]
      exact htu
    · exact False.elim (hout (Or.inl ht'))
  obtain ⟨c₂, hfix₂, hmono₂⟩ := hT.recolor c₁ u hu₁ hno_u
  refine ⟨c₂, ?_, ?_, hmono₂⟩
  · intro y hy
    exact (hfix₂ y (hZU hy)
      (fun ht' => Set.disjoint_left.mp hZT hy ht')).trans (hfixZ₁ y hy)
  · intro y hy
    exact (hfix₂ y (hS.part_subset hy)
      (fun ht' => Set.disjoint_left.mp hST hy ht')).trans (hmono₁ y hy)

/-- Either valid starting order suffices for the two-type case. -/
theorem extend_two_parts [Finite V] [Finite C]
    (c₀ : G.Coloring C) (t u : C) (htu : t ≠ u)
    (U Z S T A B P Q : Set V)
    (hcover : ∀ y ∈ U, y ∈ Z ∨ y ∈ S ∨ y ∈ T)
    (hZU : Z ⊆ U) (hZS : Disjoint Z S) (hZT : Disjoint Z T)
    (hST : Disjoint S T) (hAZ : A ⊆ Z) (hBZ : B ⊆ Z)
    (hS : BoundaryPartData G U S A P)
    (hT : BoundaryPartData G U T B Q)
    (ht : ∃ a ∈ A, c₀ a = t) (hu : ∃ b ∈ B, c₀ b = u)
    (hZt : ∀ y ∈ Z, y ∉ A → c₀ y ≠ t)
    (hZu : ∀ y ∈ Z, y ∉ B → c₀ y ≠ u)
    (hstart : (∀ y ∈ T, c₀ y ≠ t) ∨ (∀ y ∈ S, c₀ y ≠ u)) :
    ∃ c : G.Coloring C, (∀ y ∈ Z, c y = c₀ y) ∧
      (∀ y ∈ S, c y = t) ∧ (∀ y ∈ T, c y = u) := by
  rcases hstart with hs | ht'
  · exact extend_two_parts_in_order c₀ t u htu U Z S T A B P Q
      hcover hZU hZS hZT hST hAZ hBZ hS hT ht hu hZt hZu hs
  · have hcover' : ∀ y ∈ U, y ∈ Z ∨ y ∈ T ∨ y ∈ S := by
      intro y hy
      rcases hcover y hy with hz | hs | ht''
      · exact Or.inl hz
      · exact Or.inr (Or.inr hs)
      · exact Or.inr (Or.inl ht'')
    obtain ⟨c, hz, ht'', hs⟩ := extend_two_parts_in_order c₀ u t htu.symm
      U Z T S B A Q P hcover' hZU hZT hZS hST.symm hBZ hAZ
      hT hS hu ht hZu hZt ht'
    exact ⟨c, hz, hs, ht''⟩

/-- The manuscript's palettes {1,2} and {2,3} always determine a valid
starting order, because N6 avoids 1 and N5 avoids 3. Color names need not
be fixed globally when the heptagram bags are relabeled. -/
theorem two_type_starting_order
    (c : G.Coloring C) (S T : Set V) (a b d t u : C)
    (ht : t = a ∨ t = b) (hu : u = b ∨ u = d) (htu : t ≠ u)
    (hTa : ∀ y ∈ T, c y ≠ a) (hSd : ∀ y ∈ S, c y ≠ d) :
    (∀ y ∈ T, c y ≠ t) ∨ (∀ y ∈ S, c y ≠ u) := by
  rcases ht with rfl | rfl
  · exact Or.inl hTa
  · rcases hu with hu | rfl
    · exact False.elim (htu hu.symm)
    · exact Or.inr hSd

/-- The one-type case has no second boundary part and requires no ordering. -/
theorem extend_one_part [Finite V] [Finite C]
    (c₀ : G.Coloring C) (t : C) (U Z S A P : Set V)
    (hcover : ∀ y ∈ U, y ∈ Z ∨ y ∈ S)
    (hZU : Z ⊆ U) (hZS : Disjoint Z S)
    (hS : BoundaryPartData G U S A P)
    (ht : ∃ a ∈ A, c₀ a = t)
    (hZt : ∀ y ∈ Z, y ∉ A → c₀ y ≠ t) :
    ∃ c : G.Coloring C, (∀ y ∈ Z, c y = c₀ y) ∧ ∀ y ∈ S, c y = t := by
  have hno_t : ∀ y ∈ U, y ∉ S ∪ A → c₀ y ≠ t := by
    intro y hy hout
    rcases hcover y hy with hz | hs
    · exact hZt y hz (fun ha => hout (Or.inr ha))
    · exact False.elim (hout (Or.inl hs))
  obtain ⟨c, hfix, hmono⟩ := hS.recolor c₀ t ht hno_t
  exact ⟨c, fun y hy => hfix y (hZU hy)
    (fun hs => Set.disjoint_left.mp hZS hy hs), hmono⟩

end TwoP3
