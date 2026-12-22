import TwoP3Formal.LocalBoundaryPalette

/-! The final one- and two-type recoloring on the actual component piece. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

theorem LocalBoundaryGeometry.recolor_fixed_core [Finite V]
    {D L : Set V} {two : Bool} (geo : LocalBoundaryGeometry H D two)
    (hG : OddHoleFree G) (hDW : D ⊆ H.carrierᶜ)
    (hLN : L ⊆ externalNeighborhood G D)
    (hLK : ∀ v ∈ L, H.IsCompleteVertex v)
    (hN : externalNeighborhood G D ⊆ H.coloringCore)
    (hNWL : externalNeighborhood G D ⊆ H.carrier ∪ L)
    {q : ℕ} (g : FixedCoreColoring H q)
    (f₀ : (G.induce (localComponentPiece G D)).Coloring (Fin q))
    (hfix : g.AgreesOnLocalBase D L hLN hN f₀) :
    ∃ f : (G.induce (localComponentPiece G D)).Coloring (Fin q),
      ∀ v (hv : v ∈ externalNeighborhood G D),
        f ⟨v,Or.inr hv⟩ = g.coloring ⟨v,hN hv⟩ := by
  let U : Set (localComponentPiece G D) := Subtype.val ⁻¹' externalNeighborhood G D
  let Z : Set (localComponentPiece G D) := Subtype.val ⁻¹' H.localBaseBoundary D L
  let S : Set (localComponentPiece G D) :=
    Subtype.val ⁻¹' boundaryCorePart (G := G) H.bag D 4
  let T : Set (localComponentPiece G D) :=
    Subtype.val ⁻¹' boundaryCorePart (G := G) H.bag D 5
  let A : Set (localComponentPiece G D) := Subtype.val ⁻¹' H.localOppositeBoundary D 4
  let B : Set (localComponentPiece G D) := Subtype.val ⁻¹' H.localOppositeBoundary D 5
  let P : Set (localComponentPiece G D) := Subtype.val ⁻¹' {v | v ∈ D ∧ H.IsVVertex 4 v}
  let Q : Set (localComponentPiece G D) := Subtype.val ⁻¹' {v | v ∈ D ∧ H.IsVVertex 5 v}
  have h4 : LocalActiveType two 4 := Or.inl rfl
  have hZU : Z ⊆ U := fun _ hz => H.localBaseBoundary_sub_neighborhood D L hLN hz
  have hZS : Disjoint Z S := Set.disjoint_left.mpr (fun _ hz hs =>
    Set.disjoint_left.mp (H.localBaseBoundary_disjoint_active D L h4 hLK) hz hs)
  have hAZ : A ⊆ Z := fun _ ha => H.localOppositeBoundary_sub_base D L h4 ha
  have hS : BoundaryPartData (G.induce (localComponentPiece G D)) U S A P :=
    geo.boundaryPartData hG hDW hN 4 h4
  have ht : ∃ a ∈ A, f₀ a = g.bagColor 4 :=
    geo.target_witness hDW hLN hN g f₀ hfix 4 h4
  have hZt : ∀ y ∈ Z, y ∉ A → f₀ y ≠ g.bagColor 4 :=
    geo.base_avoids_target hDW hLN hLK hN g f₀ hfix 4 h4
  have finish (f : (G.induce (localComponentPiece G D)).Coloring (Fin q))
      (hfZ : ∀ v ∈ Z, f v = f₀ v)
      (hfS : ∀ v ∈ S, f v = g.bagColor 4)
      (hfT : two = true → ∀ v ∈ T, f v = g.bagColor 5) :
      ∀ v (hv : v ∈ externalNeighborhood G D),
        f ⟨v,Or.inr hv⟩ = g.coloring ⟨v,hN hv⟩ := by
    intro v hv
    rcases geo.boundary_cover L hNWL v hv with hz | hs | ⟨htwo,ht'⟩
    · exact (hfZ ⟨v,Or.inr hv⟩ hz).trans (hfix ⟨v,Or.inr hv⟩ hz)
    · exact (hfS ⟨v,Or.inr hv⟩ hs).trans (g.boundary_part_color hs (hN hv)).symm
    · exact (hfT htwo ⟨v,Or.inr hv⟩ ht').trans (g.boundary_part_color ht' (hN hv)).symm
  cases two with
  | false =>
    have hcover : ∀ y ∈ U, y ∈ Z ∨ y ∈ S := by
      intro y hy
      rcases geo.boundary_cover L hNWL y.val hy with hz | hs | ⟨hh,_⟩
      · exact Or.inl hz
      · exact Or.inr hs
      · exact Bool.false_ne_true hh |>.elim
    obtain ⟨f,hfZ,hfS⟩ := extend_one_part f₀ (g.bagColor 4) U Z S A P
      hcover hZU hZS hS ht hZt
    exact ⟨f,finish f hfZ hfS (fun hh => (Bool.false_ne_true hh).elim)⟩
  | true =>
    have h5 : LocalActiveType true 5 := Or.inr ⟨rfl,rfl⟩
    have hZT : Disjoint Z T := Set.disjoint_left.mpr (fun _ hz ht' =>
      Set.disjoint_left.mp (H.localBaseBoundary_disjoint_active D L h5 hLK) hz ht')
    have hST : Disjoint S T := Set.disjoint_left.mpr (fun _ hs ht' =>
      Set.disjoint_left.mp (H.boundaryCorePart_disjoint D (i := 4) (j := 5) (by decide)) hs ht')
    have hBZ : B ⊆ Z := fun _ hb => H.localOppositeBoundary_sub_base D L h5 hb
    have hT : BoundaryPartData (G.induce (localComponentPiece G D)) U T B Q :=
      geo.boundaryPartData hG hDW hN 5 h5
    have hu : ∃ b ∈ B, f₀ b = g.bagColor 5 :=
      geo.target_witness hDW hLN hN g f₀ hfix 5 h5
    have hZu : ∀ y ∈ Z, y ∉ B → f₀ y ≠ g.bagColor 5 :=
      geo.base_avoids_target hDW hLN hLK hN g f₀ hfix 5 h5
    have htu : g.bagColor 4 ≠ g.bagColor 5 := (g.consecutive_distinct 4).1
    have hcover : ∀ y ∈ U, y ∈ Z ∨ y ∈ S ∨ y ∈ T := by
      intro y hy
      rcases geo.boundary_cover L hNWL y.val hy with hz | hs | ⟨_,ht'⟩
      · exact Or.inl hz
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr ht')
    have hstart : (∀ y ∈ T, f₀ y ≠ g.bagColor 4) ∨ (∀ y ∈ S, f₀ y ≠ g.bagColor 5) :=
      geo.starting_order hDW hLN hLK hN g f₀ hfix
    obtain ⟨f,hfZ,hfS,hfT⟩ := extend_two_parts f₀ (g.bagColor 4) (g.bagColor 5) htu
      U Z S T A B P Q hcover hZU hZS hZT hST hAZ hBZ hS hT ht hu hZt hZu hstart
    exact ⟨f,finish f hfZ hfS (fun _ => hfT)⟩

end HeptagramBagSystem
end TwoP3
