import TwoP3Formal.HeptagramAttachments

/-! # Four occupied bags and insertion into a heptagram

These are the two four-bag cases of Appendix A.1.  All bag sizes are
arbitrary, and each use of maximality is deferred until the six axioms
have been verified for the actual one-vertex extension.
-/

namespace TwoP3
open SimpleGraph
namespace FullHeptagram
variable {V : Type*} {G : SimpleGraph V} {b : V → Fin 7} {N : V → Prop}

private def FourShapeA (i : Fin 7) : Prop := i=0 ∨ i=1 ∨ i=3 ∨ i=4
private def FourShapeB (i : Fin 7) : Prop := i=0 ∨ i=2 ∨ i=3 ∨ i=4
private instance (i : Fin 7) : Decidable (FourShapeA i) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
private instance (i : Fin 7) : Decidable (FourShapeB i) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem no_four_shapeB (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀i, OccupiedBag b N i ↔ FourShapeB i) : False := by
  classical
  have hmiss (z : V) (hz : b z=5 ∨ b z=6) : ¬N z := by
    intro hn
    rcases hz with hz | hz
    · simpa [FourShapeB] using (hs 5).mp ⟨z,hz,hn⟩
    · simpa [FourShapeB] using (hs 6).mp ⟨z,hz,hn⟩
  obtain ⟨n2,hn2,hNn2⟩ := (hs 2).mpr (by decide)
  have to3 : ∃n3, b n3=3 ∧ N n3 ∧ G.Adj n2 n3 := by
    apply Classical.byContradiction
    intro hh
    have hno (v : V) (hv : b v=3) (hNv : N v) : ¬G.Adj n2 v :=
      fun he => hh ⟨v,hv,hNv,he⟩
    obtain ⟨n3,hn3,hNn3⟩ := (hs 3).mpr (by decide)
    obtain ⟨m3,hm3,he⟩ := (h.linked_consecutive 2).1 n2 hn2
    have hNm3 : ¬N m3 := fun hh => hno m3 hm3 hh he
    have h45 := (h.complete_consecutive_or_two_later 2).resolve_left
      (fun hc => hno n3 hn3 hNn3 (hc n2 n3 hn2 hn3))
    have h35 := h.complete_two_of_complete_right 3 h45
    obtain ⟨w5,hw5⟩ := h.bag_surjective 5
    exact VertexExtension.no_neighbor_path3 hG.2 n2 m3 w5 n3 hNn2 hNn3 hNm3
      (hmiss w5 (Or.inl hw5)) he (h35 m3 w5 hm3 hw5) (h35 n3 w5 hn3 hw5).symm
      (h.nonadjacent_of_opposite _ _ (by rw [hn2,hw5]; decide)) (hno n3 hn3 hNn3)
      (h.same_bag_nonadjacent _ _ (by rw [hm3,hn3]; decide))
  obtain ⟨n3,hn3,hNn3,h23⟩ := to3
  have to4 : ∃n4, b n4=4 ∧ N n4 ∧ G.Adj n3 n4 := by
    apply Classical.byContradiction
    intro hh
    obtain ⟨m4,hm4,he⟩ := (h.linked_consecutive 3).1 n3 hn3
    have hNm4 : ¬N m4 := fun hn => hh ⟨m4,hm4,hn,he⟩
    obtain ⟨n0,hn0,hNn0⟩ := (hs 0).mpr (by decide)
    obtain ⟨w6,hw6,h06,h46⟩ := h.common_neighbor 2 6 (by decide) n0 m4 hn0 hm4
    exact VertexExtension.no_neighbor_path3 hG.2 n3 m4 w6 n0 hNn3 hNn0 hNm4
      (hmiss w6 (Or.inr hw6)) he h46 h06.symm
      (h.nonadjacent_of_opposite _ _ (by rw [hn3,hw6]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [hn3,hn0]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [hm4,hn0]; decide))
  obtain ⟨n4,hn4,hNn4,h34⟩ := to4
  have to0 : ∃n0, b n0=0 ∧ N n0 ∧ G.Adj n2 n0 := by
    apply Classical.byContradiction
    intro hh
    have hno (v : V) (hv : b v=0) (hNv : N v) : ¬G.Adj n2 v :=
      fun he => hh ⟨v,hv,hNv,he⟩
    obtain ⟨n0,hn0,hNn0⟩ := (hs 0).mpr (by decide)
    obtain ⟨m0,hm0,he⟩ := (h.linked_distance_two 0).2 n2 hn2
    have hNm0 : ¬N m0 := fun hn => hno m0 hm0 hn he.symm
    have hc := h.complete_transfer 2 0 6 0
      (fun hc => hno n0 hn0 hNn0 (hc n2 n0 hn2 hn0)) (by decide)
    obtain ⟨w6,hw6⟩ := h.bag_surjective 6
    exact VertexExtension.no_neighbor_path3 hG.2 n2 m0 w6 n0 hNn2 hNn0 hNm0
      (hmiss w6 (Or.inr hw6)) he.symm (hc w6 m0 hw6 hm0).symm (hc w6 n0 hw6 hn0)
      (h.nonadjacent_of_opposite _ _ (by rw [hn2,hw6]; decide)) (hno n0 hn0 hNn0)
      (h.same_bag_nonadjacent _ _ (by rw [hm0,hn0]))
  obtain ⟨n0,hn0,hNn0,h20⟩ := to0
  obtain ⟨w5,hw5,h05,h45⟩ := h.common_neighbor 2 5 (by decide) n0 n4 hn0 hn4
  have h24 := h.close_triangle 2 n2 n3 n4 hn2 hn3 hn4 h23 h34
  have h35 := h.close_triangle 3 n3 n4 w5 hn3 hn4 hw5 h34 h45
  apply hG.no_co2P3 (some n3) (some n0) (some n4) (some n2) (some w5) none
  · exact h34
  · exact hNn2
  · exact h23.symm
  · exact h35
  · exact hNn3
  · exact h20.symm
  · exact h05
  · exact hNn0
  · exact h24.symm
  · exact h45
  · exact hNn4
  · exact h.nonadjacent_of_opposite _ _ (by rw [hn3,hn0]; decide)
  · exact h.nonadjacent_of_opposite _ _ (by rw [hn0,hn4]; decide)
  · exact h.nonadjacent_of_opposite _ _ (by rw [hn2,hw5]; decide)
  · exact hmiss w5 (Or.inl hw5)

private theorem reflect_shapeA
    (hs : ∀i, OccupiedBag b N i ↔ FourShapeA i) :
    ∀i, OccupiedBag (fun v => 4-b v) N i ↔ FourShapeA i := by
  have hi : ∀i : Fin 7, FourShapeA (4-i) ↔ FourShapeA i := by decide
  intro i
  constructor
  · rintro ⟨v,hv,hNv⟩
    apply (hi i).mp
    apply (hs (4-i)).mp
    exact ⟨v,by rw [←hv]; ring,hNv⟩
  · intro hp
    obtain ⟨v,hv,hNv⟩ := (hs (4-i)).mpr ((hi i).mpr hp)
    exact ⟨v,by change 4-b v=i; rw [hv]; ring,hNv⟩

private theorem reflect_four (h : FullHeptagram G b) :
    FullHeptagram G (fun v => 4-b v) := by
  have hh := h.reflect.rotate 3
  convert hh using 1
  funext v
  have he : (4 : Fin 7) = -3 := by decide
  rw [he]
  ring

private theorem shapeA_missing
    (hs : ∀i, OccupiedBag b N i ↔ FourShapeA i)
    (z : V) (hz : b z=2 ∨ b z=5 ∨ b z=6) : ¬N z := by
  intro hn
  rcases hz with hz | hz | hz
  · simpa [FourShapeA] using (hs 2).mp ⟨z,hz,hn⟩
  · simpa [FourShapeA] using (hs 5).mp ⟨z,hz,hn⟩
  · simpa [FourShapeA] using (hs 6).mp ⟨z,hz,hn⟩

private theorem shapeA_a1 (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀i, OccupiedBag b N i ↔ FourShapeA i)
    (n1 n3 : V) (hn1 : b n1=1) (hn3 : b n3=3)
    (hNn1 : N n1) (hNn3 : N n3) : G.Adj n1 n3 := by
  classical
  by_contra hh
  obtain ⟨w5,hw5,h35⟩ := (h.linked_distance_two 3).1 n3 hn3
  obtain ⟨w6,hw6,h16,h56⟩ := h.common_neighbor 3 6 (by decide) n1 w5 hn1 hw5
  exact VertexExtension.no_neighbor_path3 hG.2 n3 w5 w6 n1 hNn3 hNn1
    (shapeA_missing hs w5 (Or.inr (Or.inl hw5)))
    (shapeA_missing hs w6 (Or.inr (Or.inr hw6))) h35 h56 h16.symm
    (h.nonadjacent_of_opposite _ _ (by rw [hn3,hw6]; decide))
    (fun he => hh he.symm)
    (h.nonadjacent_of_opposite _ _ (by rw [hw5,hn1]; decide))

private theorem shapeA_a2 (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀i, OccupiedBag b N i ↔ FourShapeA i)
    (n3 m4 : V) (hn3 : b n3=3) (hm4 : b m4=4)
    (hNn3 : N n3) (hNm4 : ¬N m4) : ¬G.Adj n3 m4 := by
  intro he
  obtain ⟨n0,hn0,hNn0⟩ := (hs 0).mpr (by decide)
  obtain ⟨w6,hw6,h06,h46⟩ := h.common_neighbor 2 6 (by decide) n0 m4 hn0 hm4
  exact VertexExtension.no_neighbor_path3 hG.2 n0 w6 m4 n3 hNn0 hNn3
    (shapeA_missing hs w6 (Or.inr (Or.inr hw6))) hNm4 h06 h46.symm he.symm
    (h.nonadjacent_of_opposite _ _ (by rw [hn0,hm4]; decide))
    (h.nonadjacent_of_opposite _ _ (by rw [hn0,hn3]; decide))
    (h.nonadjacent_of_opposite _ _ (by rw [hw6,hn3]; decide))

private theorem shapeA_b2 (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀i, OccupiedBag b N i ↔ FourShapeA i)
    (m3 n4 : V) (hm3 : b m3=3) (hn4 : b n4=4)
    (hNm3 : ¬N m3) (hNn4 : N n4) : G.Adj m3 n4 := by
  classical
  by_contra hh
  obtain ⟨w5,hw5,h35⟩ := (h.linked_distance_two 3).1 m3 hm3
  have h45 : G.Adj n4 w5 := by
    by_contra hn
    exact h.miss_triangle 3 m3 n4 w5 hm3 hn4 hw5 hh hn h35
  have hc := h.complete_transfer 3 4 1 3 (fun hc => hh (hc m3 n4 hm3 hn4)) (by decide)
  obtain ⟨n1,hn1,hNn1⟩ := (hs 1).mpr (by decide)
  exact VertexExtension.no_neighbor_path3 hG.2 n1 m3 w5 n4 hNn1 hNn4 hNm3
    (shapeA_missing hs w5 (Or.inr (Or.inl hw5))) (hc n1 m3 hn1 hm3) h35 h45.symm
    (h.nonadjacent_of_opposite _ _ (by rw [hn1,hw5]; decide))
    (h.nonadjacent_of_opposite _ _ (by rw [hn1,hn4]; decide)) hh

private theorem shapeA_c1 (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀i, OccupiedBag b N i ↔ FourShapeA i)
    (w5 m3 n4 : V) (hw5 : b w5=5) (hm3 : b m3=3) (hn4 : b n4=4)
    (hNm3 : ¬N m3) (hNn4 : N n4) (he : G.Adj w5 m3) : G.Adj w5 n4 := by
  classical
  by_contra hh
  have h34 : G.Adj m3 n4 := by
    by_contra hn
    exact h.miss_triangle 3 m3 n4 w5 hm3 hn4 hw5 hn (fun he => hh he.symm) he.symm
  have hc := h.complete_transfer 4 5 0 5
    (fun hc => hh (hc n4 w5 hn4 hw5).symm) (by decide)
  obtain ⟨n0,hn0,hNn0⟩ := (hs 0).mpr (by decide)
  exact VertexExtension.no_neighbor_path3 hG.2 n0 w5 m3 n4 hNn0 hNn4
    (shapeA_missing hs w5 (Or.inr (Or.inl hw5))) hNm3 (hc n0 w5 hn0 hw5) he h34
    (h.nonadjacent_of_opposite _ _ (by rw [hn0,hm3]; decide))
    (h.nonadjacent_of_opposite _ _ (by rw [hn0,hn4]; decide)) hh

private theorem shapeA_c2 (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀i, OccupiedBag b N i ↔ FourShapeA i)
    (m1 n3 n4 : V) (hm1 : b m1=1) (hn3 : b n3=3) (hn4 : b n4=4)
    (hNm1 : ¬N m1) (hNn3 : N n3) (hNn4 : N n4) : G.Adj n3 n4 := by
  classical
  by_contra hh
  have hc := h.complete_transfer 3 4 1 3 (fun hc => hh (hc n3 n4 hn3 hn4)) (by decide)
  obtain ⟨w6,hw6,h46,h16⟩ := h.common_neighbor 6 6 (by decide) n4 m1 hn4 hm1
  exact VertexExtension.no_neighbor_path3 hG.2 n3 m1 w6 n4 hNn3 hNn4 hNm1
    (shapeA_missing hs w6 (Or.inr (Or.inr hw6))) (hc m1 n3 hm1 hn3).symm h16 h46.symm
    (h.nonadjacent_of_opposite _ _ (by rw [hn3,hw6]; decide)) hh
    (h.nonadjacent_of_opposite _ _ (by rw [hm1,hn4]; decide))

private structure FourInsertionData (G : SimpleGraph V) (b : V → Fin 7) (N : V → Prop) : Prop where
  occupied : ∀i, OccupiedBag b N i ↔ FourShapeA i
  a1 : ∀u v, b u=1 → b v=3 → N u → N v → G.Adj u v
  a2 : ∀u v, b u=3 → b v=4 → N u → ¬N v → ¬G.Adj u v
  ar2 : ∀u v, b u=1 → b v=0 → N u → ¬N v → ¬G.Adj u v
  b1 : ∀u v, b u=1 → b v=3 → ¬N u → ¬N v → ¬G.Adj u v
  b2 : ∀u v, b u=3 → b v=4 → ¬N u → N v → G.Adj u v
  br2 : ∀u v, b u=1 → b v=0 → ¬N u → N v → G.Adj u v
  c1 : ∀w u v, b w=5 → b u=3 → b v=4 → ¬N u → N v → G.Adj w u → G.Adj w v
  cr1 : ∀w u v, b w=6 → b u=1 → b v=0 → ¬N u → N v → G.Adj w u → G.Adj w v
  c2 : ∀m u v, b m=1 → b u=3 → b v=4 → ¬N m → N u → N v → G.Adj u v
  cr2 : ∀m u v, b m=3 → b u=1 → b v=0 → ¬N m → N u → N v → G.Adj u v

private theorem shapeA_insertion_data (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hs : ∀i, OccupiedBag b N i ↔ FourShapeA i) : FourInsertionData G b N := by
  have hr := h.reflect_four
  have hsr := reflect_shapeA hs
  have har2 (u v : V) (hu : b u=1) (hv : b v=0) (hNu : N u) (hNv : ¬N v) :
      ¬G.Adj u v := hr.shapeA_a2 hG hsr u v
        (by change 4-b u=3; rw [hu]; decide) (by change 4-b v=4; rw [hv]; decide) hNu hNv
  have hbr2 (u v : V) (hu : b u=1) (hv : b v=0) (hNu : ¬N u) (hNv : N v) :
      G.Adj u v := hr.shapeA_b2 hG hsr u v
        (by change 4-b u=3; rw [hu]; decide) (by change 4-b v=4; rw [hv]; decide) hNu hNv
  refine ⟨hs,h.shapeA_a1 hG hs,h.shapeA_a2 hG hs,har2,?_,h.shapeA_b2 hG hs,hbr2,
    h.shapeA_c1 hG hs,?_,h.shapeA_c2 hG hs,?_⟩
  · intro m1 m3 hm1 hm3 hNm1 hNm3 he
    obtain ⟨n0,hn0,hNn0⟩ := (hs 0).mpr (by decide)
    obtain ⟨n4,hn4,hNn4⟩ := (hs 4).mpr (by decide)
    exact VertexExtension.no_neighbor_path3 hG.2 n0 m1 m3 n4 hNn0 hNn4 hNm1 hNm3
      (hbr2 m1 n0 hm1 hn0 hNm1 hNn0).symm he (h.shapeA_b2 hG hs m3 n4 hm3 hn4 hNm3 hNn4)
      (h.nonadjacent_of_opposite _ _ (by rw [hn0,hm3]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [hn0,hn4]; decide))
      (h.nonadjacent_of_opposite _ _ (by rw [hm1,hn4]; decide))
  · intro w u v hw hu hv hNu hNv he
    exact hr.shapeA_c1 hG hsr w u v
      (by change 4-b w=5; rw [hw]; decide)
      (by change 4-b u=3; rw [hu]; decide)
      (by change 4-b v=4; rw [hv]; decide) hNu hNv he
  · intro m u v hm hu hv hNm hNu hNv
    exact hr.shapeA_c2 hG hsr m u v
      (by change 4-b m=1; rw [hm]; decide)
      (by change 4-b u=3; rw [hu]; decide)
      (by change 4-b v=4; rw [hv]; decide) hNm hNu hNv

private def insertBag (b : V → Fin 7) : Option V → Fin 7 := fun x => x.elim 2 b

private theorem FourInsertionData.extension
    (d : FourInsertionData G b N) (h : FullHeptagram G b) :
    FullHeptagram (VertexExtension G N) (insertBag b) := by
  classical
  have hmiss := shapeA_missing d.occupied
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨v,hv⟩ := h.bag_surjective i
    exact ⟨some v,hv⟩
  · rintro (_ | u) (_ | v) he
    · simp [VertexExtension]
    · exact hmiss v (Or.inl he.symm)
    · exact hmiss u (Or.inl he)
    · exact h.same_bag_nonadjacent u v he
  · rintro (_ | u) (_ | v) he
    · simp [VertexExtension]
    · exact hmiss v (Or.inr (Or.inl he))
    · have hu : b u=6 := by
        change 2=b u+3 at he
        exact eq_sub_of_add_eq he.symm
      exact hmiss u (Or.inr (Or.inr hu))
    · exact h.opposite_nonadjacent u v he
  · intro i
    constructor
    · rintro (_ | u) hu
      · have hi : i=2 := hu.symm
        subst i
        obtain ⟨v,hv,hNv⟩ := (d.occupied 3).mpr (by decide)
        exact ⟨some v,hv,hNv⟩
      · obtain ⟨v,hv,he⟩ := (h.linked_consecutive i).1 u hu
        exact ⟨some v,hv,he⟩
    · rintro (_ | v) hv
      · have hi : i=1 := by
          change 2=i+1 at hv
          exact eq_sub_of_add_eq hv.symm
        subst i
        obtain ⟨u,hu,hNu⟩ := (d.occupied 1).mpr (by decide)
        exact ⟨some u,hu,hNu⟩
      · obtain ⟨u,hu,he⟩ := (h.linked_consecutive i).2 v hv
        exact ⟨some u,hu,he⟩
  · intro i
    constructor
    · rintro (_ | u) hu
      · have hi : i=2 := hu.symm
        subst i
        obtain ⟨v,hv,hNv⟩ := (d.occupied 4).mpr (by decide)
        exact ⟨some v,hv,hNv⟩
      · obtain ⟨v,hv,he⟩ := (h.linked_distance_two i).1 u hu
        exact ⟨some v,hv,he⟩
    · rintro (_ | v) hv
      · have hi : i=0 := by
          change 2=i+2 at hv
          exact eq_sub_of_add_eq hv.symm
        subst i
        obtain ⟨u,hu,hNu⟩ := (d.occupied 0).mpr (by decide)
        exact ⟨some u,hu,hNu⟩
      · obtain ⟨u,hu,he⟩ := (h.linked_distance_two i).2 v hv
        exact ⟨some u,hu,he⟩
  · rintro i (_ | u) (_ | v) (_ | w) hu hv hw huv hvw
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw
      exact ((by decide : ¬((2 : Fin 7)=2+1)) hv).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw
      exact ((by decide : ¬((2 : Fin 7)=2+1)) hv).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw
      exact ((by decide : ¬((2 : Fin 7)=2+2)) hw).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw
      exact Classical.byContradiction (fun hn => d.a2 v w hv hw huv hn hvw)
    · have hi : i=1 := eq_sub_of_add_eq hv.symm
      rw [hi] at hu hv hw
      exact ((by decide : ¬((2 : Fin 7)=1+2)) hw).elim
    · have hi : i=1 := eq_sub_of_add_eq hv.symm
      rw [hi] at hu hv hw
      exact d.a1 u w hu hw huv hvw
    · have hi : i=0 := eq_sub_of_add_eq hw.symm
      rw [hi] at hu hv hw
      exact Classical.byContradiction (fun hn => d.ar2 v u hv hu hvw hn huv.symm)
    · exact h.close_triangle i u v w hu hv hw huv hvw
  · rintro i (_ | u) (_ | v) (_ | w) hu hv hw huv hvw
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw
      exact ((by decide : ¬((2 : Fin 7)=2+1)) hv).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw
      exact ((by decide : ¬((2 : Fin 7)=2+1)) hv).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw
      exact ((by decide : ¬((2 : Fin 7)=2+2)) hw).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw
      exact fun hn => hvw (d.b2 v w hv hw huv hn)
    · have hi : i=1 := eq_sub_of_add_eq hv.symm
      rw [hi] at hu hv hw
      exact ((by decide : ¬((2 : Fin 7)=1+2)) hw).elim
    · have hi : i=1 := eq_sub_of_add_eq hv.symm
      rw [hi] at hu hv hw
      exact d.b1 u w hu hw huv hvw
    · have hi : i=0 := eq_sub_of_add_eq hw.symm
      rw [hi] at hu hv hw
      exact fun hn => huv (d.br2 v u hv hu hvw hn).symm
    · exact h.miss_triangle i u v w hu hv hw huv hvw
  · rintro i (_ | u) (_ | v) (_ | w) (_ | x) hu hv hw hx huw hvx
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw hx
      exact ((by decide : ¬((2 : Fin 7)=2+1)) hv).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw hx
      exact ((by decide : ¬((2 : Fin 7)=2+1)) hv).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw hx
      exact ((by decide : ¬((2 : Fin 7)=2+1)) hv).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw hx
      exact ((by decide : ¬((2 : Fin 7)=2+1)) hv).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw hx
      exact ((by decide : ¬((2 : Fin 7)=2+2)) hw).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw hx
      exact ((by decide : ¬((2 : Fin 7)=2+2)) hw).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw hx
      exact ((by decide : ¬((2 : Fin 7)=2+3)) hx).elim
    · have hi : i=2 := hu.symm
      rw [hi] at hu hv hw hx
      by_cases hn : N v
      · exact Or.inl hn
      · exact Or.inr (d.c1 x v w hx hv hw hn huw hvx.symm).symm
    · have hi : i=1 := eq_sub_of_add_eq hv.symm
      rw [hi] at hu hv hw hx
      exact ((by decide : ¬((2 : Fin 7)=1+2)) hw).elim
    · have hi : i=1 := eq_sub_of_add_eq hv.symm
      rw [hi] at hu hv hw hx
      exact ((by decide : ¬((2 : Fin 7)=1+2)) hw).elim
    · have hi : i=1 := eq_sub_of_add_eq hv.symm
      rw [hi] at hu hv hw hx
      exact ((by decide : ¬((2 : Fin 7)=1+3)) hx).elim
    · have hi : i=1 := eq_sub_of_add_eq hv.symm
      rw [hi] at hu hv hw hx
      by_cases hn : N u
      · exact Or.inl hn
      · have hnw : N w := Classical.byContradiction (fun hnw => d.b1 u w hu hw hn hnw huw)
        exact Or.inr (d.c2 u w x hu hw hx hn hnw hvx)
    · have hi : i=0 := eq_sub_of_add_eq hw.symm
      rw [hi] at hu hv hw hx
      exact ((by decide : ¬((2 : Fin 7)=0+3)) hx).elim
    · have hi : i=0 := eq_sub_of_add_eq hw.symm
      rw [hi] at hu hv hw hx
      by_cases hn : N x
      · exact Or.inr hn
      · have hnv : N v := Classical.byContradiction (fun hnv => d.b1 v x hv hx hnv hn hvx)
        exact Or.inl (d.cr2 x v u hx hv hu hn hnv huw).symm
    · have hi : i=6 := eq_sub_of_add_eq hx.symm
      rw [hi] at hu hv hw hx
      by_cases hn : N w
      · exact Or.inr hn
      · exact Or.inl (d.cr1 u w v hu hw hv hn hvx huw)
    · exact h.cross_edges i u v w x hu hv hw hx huw hvx

private theorem four_index_pattern :
    ∀p : Fin 7 → Bool, (Finset.univ.filter (fun i => p i=true)).card=4 →
      (∀i,p (i-2)=true → p (i+2)=true → p (i-1)=true ∨ p (i+1)=true) →
      ∃r, (∀i,p (i+r)=true ↔ FourShapeA i) ∨
        (∀i,p (i+r)=true ↔ FourShapeB i) ∨
        (∀i,p (r-i)=true ↔ FourShapeB i) := by decide +kernel

/-- In the four-bag case the actual external vertex can be inserted into
one old bag while preserving every heptagram axiom. -/
theorem insertion_of_four_occupied (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hcount : (occupiedIndices b N).card=4) :
    ∃k : Fin 7, FullHeptagram (VertexExtension G N) (fun x => x.elim k b) := by
  classical
  let p : Fin 7 → Bool := fun i => decide (OccupiedBag b N i)
  have hcard : (Finset.univ.filter (fun i => p i=true)).card=4 := by
    simpa [p,occupiedIndices] using hcount
  have hbetween : ∀i,p (i-2)=true → p (i+2)=true → p (i-1)=true ∨ p (i+1)=true := by
    simpa [p] using h.occupied_between_opposite hG.2
  obtain ⟨r,hr⟩ := four_index_pattern p hcard hbetween
  have hrot (i : Fin 7) : OccupiedBag (fun v => b v-r) N i ↔ OccupiedBag b N (i+r) := by
    constructor
    · rintro ⟨v,hv,hNv⟩
      exact ⟨v,sub_eq_iff_eq_add.mp hv,hNv⟩
    · rintro ⟨v,hv,hNv⟩
      exact ⟨v,by simp [hv],hNv⟩
  rcases hr with hr | hr | hr
  · have hs : ∀i,OccupiedBag (fun v => b v-r) N i ↔ FourShapeA i := by
      intro i
      exact (hrot i).trans (by simpa [p] using hr i)
    have hext := ((h.rotate r).shapeA_insertion_data hG hs).extension (h.rotate r)
    refine ⟨2+r,?_⟩
    convert hext.rotate (-r) using 1
    funext x
    cases x <;> simp [insertBag]
  · exfalso
    apply (h.rotate r).no_four_shapeB hG
    intro i
    exact (hrot i).trans (by simpa [p] using hr i)
  · exfalso
    have hrf : FullHeptagram G (fun v => r-b v) := by
      convert h.reflect.rotate (-r) using 1
      funext v
      ring
    apply hrf.no_four_shapeB hG
    intro i
    have he : OccupiedBag (fun v => r-b v) N i ↔ OccupiedBag b N (r-i) := by
      constructor
      · rintro ⟨v,hv,hNv⟩
        exact ⟨v,by rw [←hv]; ring,hNv⟩
      · rintro ⟨v,hv,hNv⟩
        exact ⟨v,by change r-b v=i; rw [hv]; ring,hNv⟩
    exact he.trans (by simpa [p] using hr i)

theorem occupied_count_ne_four (h : FullHeptagram G b)
    (hG : Admissible (VertexExtension G N))
    (hmax : ∀k : Fin 7, ¬FullHeptagram (VertexExtension G N) (fun x => x.elim k b)) :
    (occupiedIndices b N).card ≠ 4 := by
  intro hc
  obtain ⟨k,hk⟩ := h.insertion_of_four_occupied hG hc
  exact hmax k hk

end FullHeptagram
end TwoP3
