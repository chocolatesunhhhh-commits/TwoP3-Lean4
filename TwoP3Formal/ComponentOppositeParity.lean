import TwoP3Formal.ComponentOppositePaths

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Core bags available to close a central-to-opposite path. -/
def OppositeClosureBag (t j r : Fin 7) : Prop :=
  r=t-2 ∨ r=t+2 ∨ (j=t-3 ∧ r=t-1) ∨ (j=t+3 ∧ r=t+1)

instance (t j r : Fin 7) : Decidable (OppositeClosureBag t j r) := by
  unfold OppositeClosureBag
  infer_instance

namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

 theorem opposite_common_neighbor (a b : H.carrier) (t r : Fin 7)
    (ha : H.bag a=t) (hb : H.bag b=t-3 ∨ H.bag b=t+3)
    (hr : OppositeClosureBag t (H.bag b) r) :
    ∃f : H.carrier,H.bag f=r ∧ G.Adj a f ∧ G.Adj b f := by
  rcases hb with hb | hb
  · have hri : r=(t+2)-3 ∨ r=t+2 ∨ r=(t+2)+3 := by
      have hh : ∀t j r : Fin 7,j=t-3 → OppositeClosureBag t j r →
        r=(t+2)-3 ∨ r=t+2 ∨ r=(t+2)+3 := by decide
      exact hh t _ r hb hr
    exact H.axioms.common_neighbor (t+2) r hri a b
      (by rw [ha]; ring) (by rw [hb]; fin_cases t <;> decide)
  · have hri : r=(t-2)-3 ∨ r=t-2 ∨ r=(t-2)+3 := by
      have hh : ∀t j r : Fin 7,j=t+3 → OppositeClosureBag t j r →
        r=(t-2)-3 ∨ r=t-2 ∨ r=(t-2)+3 := by decide
      exact hh t _ r hb hr
    obtain ⟨f,hf,hbf,haf⟩ := H.axioms.common_neighbor (t-2) r hri b a
      (by rw [hb]; fin_cases t <;> decide) (by rw [ha]; ring)
    exact ⟨f,hf,haf,hbf⟩

/-- The parity part of n7.4, closed through a genuinely missing core bag. -/
theorem central_opposite_path_even_of_missing
    (hG : OddHoleFree G) (D : Set V) (hDW : D ⊆ H.carrierᶜ)
    (t : Fin 7) (a b : H.carrier) (ha : H.bag a=t)
    (hb : H.bag b=t-3 ∨ H.bag b=t+3) (r : Fin 7)
    (hr : OppositeClosureBag t (H.bag b) r)
    (hmiss : ∀x∈D,∀w : H.carrier,H.bag w=r → ¬G.Adj x w)
    (p : G.Walk a.val b.val) (hp : InducedWalk p) (hpD : InteriorIn p D) :
    Even p.length := by
  obtain ⟨f,hf,haf,hbf⟩ := opposite_common_neighbor a b t r ha hb hr
  have hinds : r≠t ∧ r≠H.bag b := by
    have hh : ∀t j r : Fin 7,(j=t-3 ∨ j=t+3) → OppositeClosureBag t j r →
      r≠t ∧ r≠j := by decide
    exact hh t _ r hb hr
  have hfa : f.val≠a.val := by
    intro he
    have hh := congrArg H.bag (Subtype.ext he)
    exact hinds.1 (hf.symm.trans (hh.trans ha))
  have hfb : f.val≠b.val := by
    intro he
    exact hinds.2 (hf.symm.trans (congrArg H.bag (Subtype.ext he)))
  have hfP : f.val∉p.support := not_mem_support_of_interior_avoids p hpD
    (fun hh => hDW hh f.property) hfa hfb
  have hnadj : ¬G.Adj a b := H.axioms.nonadjacent_of_opposite a b (by
    rcases hb with hb | hb
    · exact Or.inr (by rw [ha,hb]; ring)
    · exact Or.inl (by rw [ha,hb]))
  exact hG.even_of_external_common_neighbor p hp hnadj f hfP haf.symm hbf.symm
    (fun k hk0 hkl he => hmiss _ (hpD k hk0 hkl) f hf he.symm)

end HeptagramBagSystem
end TwoP3
