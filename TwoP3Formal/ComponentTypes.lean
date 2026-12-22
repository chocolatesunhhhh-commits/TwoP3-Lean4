import TwoP3Formal.PathObstructionTheorem
import TwoP3Formal.PathParityAssembly
import TwoP3Formal.ThreeTypeExclusion

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

def OccursIn (H : HeptagramBagSystem G) (D : Set V) (i : Fin 7) : Prop :=
  ∃v∈D,H.IsVVertex i v

variable {H : HeptagramBagSystem G}

/-- A class of types closed under consecutive present types is constant
along an induced path, by splitting at its internal V-vertices. -/
theorem types_closed_along_path (htypes : H.VTypePathRestriction)
    (D : Set V) (hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x)
    (P : Fin 7 → Prop)
    (hclosed : ∀i j,H.OccursIn D i → P i → H.OccursIn D j →
      (j=i ∨ j=i-1 ∨ j=i+1) → P j)
    {u v : V} (p : G.Walk u v) (hp : InducedWalk p)
    (hpD : ∀x∈p.support,x∈D) {i j : Fin 7}
    (hu : H.IsVVertex i u) (hi : P i) (hv : H.IsVVertex j v) : P j := by
  classical
  have aux : ∀n : ℕ, ∀{a b : V}(q : G.Walk a b),q.length=n → InducedWalk q →
      (∀x∈q.support,x∈D) → ∀s r,H.IsVVertex s a → P s → H.IsVVertex r b → P r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b q hqn hq hqD s r ha hs hb
      by_cases hint : ∃k,0<k ∧ k<q.length ∧ ∃t,H.IsVVertex t (q.getVert k)
      · obtain ⟨k,hk0,hkl,t,hkt⟩ := hint
        have hleft : (q.take k).length<n := by
          rw [walk_length_take,Nat.min_eq_left hkl.le]
          omega
        have hright : (q.drop k).length<n := by rw [walk_length_drop]; omega
        have ht : P t := ih _ hleft (q.take k) rfl (hq.take k)
          (fun x hx => hqD x (walk_support_take_subset q k x hx)) s t ha hs hkt
        exact ih _ hright (q.drop k) rfl (hq.drop k hkl.le)
          (fun x hx => hqD x (walk_support_drop_subset q k x hx)) t r hkt ht hb
      · apply hclosed s r ⟨a,hqD a q.start_mem_support,ha⟩ hs
          ⟨b,hqD b q.end_mem_support,hb⟩
        apply htypes q hq ha hb
        intro k hk0 hkl
        refine ⟨(hout _ (hqD _ (q.getVert_mem_support k))).1,
          (hout _ (hqD _ (q.getVert_mem_support k))).2,?_⟩
        intro t hkt
        exact hint ⟨k,hk0,hkl,t,hkt⟩
  exact aux p.length p rfl hp hpD i j hu hi hv

theorem types_closed_on_connected (htypes : H.VTypePathRestriction)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x)
    (P : Fin 7 → Prop)
    (hclosed : ∀i j,H.OccursIn D i → P i → H.OccursIn D j →
      (j=i ∨ j=i-1 ∨ j=i+1) → P j)
    {i : Fin 7} (hi : H.OccursIn D i) (hPi : P i) :
    ∀j,H.OccursIn D j → P j := by
  intro j hj
  obtain ⟨u,hu,hiu⟩ := hi
  obtain ⟨v,hv,hjv⟩ := hj
  obtain ⟨p,hp⟩ := (hD ⟨u,hu⟩ ⟨v,hv⟩).exists_walk_length_eq_dist
  let q := p.map (SimpleGraph.Embedding.induce D).toHom
  have hq : InducedWalk q :=
    (inducedWalk_of_length_eq_dist p hp).map (SimpleGraph.Embedding.induce D)
  have hqD : ∀z∈q.support,z∈D := by
    intro z hz
    obtain ⟨k,hk,_⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    have hh : (p.getVert k).val=z := by simpa only [q,walk_getVert_map] using hk
    exact hh ▸ (p.getVert k).property
  exact types_closed_along_path htypes D hout P hclosed q hq hqD hiu hPi hjv

private theorem pair_near_indices : ∀r a b : Fin 7,
    (a=r ∨ a=r+1) → (b=a ∨ b=a-1 ∨ b=a+1) →
      (b=r ∨ b=r+1) ∨ b=r-1 ∨ b=r+2 := by decide

/-- In a seven-cycle with no three consecutive occupied indices, the
component containing any occupied index fits in an adjacent pair. -/
theorem type_pair_closed (S : Fin 7 → Prop)
    (hthree : ∀r,¬(S r ∧ S (r+1) ∧ S (r+2)))
    (i : Fin 7) (hi : S i) :
    ∃r : Fin 7,(i=r ∨ i=r+1) ∧ ∀a b,S a → (a=r ∨ a=r+1) →
      S b → (b=a ∨ b=a-1 ∨ b=a+1) → b=r ∨ b=r+1 := by
  classical
  by_cases hi1 : S (i+1)
  · refine ⟨i,Or.inl rfl,?_⟩
    intro a b ha har hb hba
    rcases pair_near_indices i a b har hba with h | h | h
    · exact h
    · subst b
      exact (hthree (i-1) ⟨hb,by convert hi using 1 <;> ring,by convert hi1 using 1 <;> ring⟩).elim
    · subst b
      exact (hthree i ⟨hi,hi1,hb⟩).elim
  · refine ⟨i-1,Or.inr (by ring),?_⟩
    intro a b ha har hb hba
    rcases pair_near_indices (i-1) a b har hba with h | h | h
    · exact h
    · have hbi : b=i-2 := by rw [h]; ring
      have hai : a=i-1 := by
        rcases har with h | h
        · exact h
        · have ha0 : a=i := by rw [h]; ring
          have hn : ∀i b : Fin 7,b=i-2 → ¬(b=i ∨ b=i-1 ∨ b=i+1) := by decide
          exact (hn i b hbi (ha0 ▸ hba)).elim
      apply False.elim
      apply hthree (i-2)
      refine ⟨hbi ▸ hb,?_,?_⟩
      · have hh : (i-2)+1=i-1 := by ring
        exact hh.symm ▸ (hai ▸ ha)
      · have hh : (i-2)+2=i := by ring
        exact hh.symm ▸ hi
    · have hbi : b=i+1 := by rw [h]; ring
      exact (hi1 (hbi ▸ hb)).elim

/-- The generic component-typing step in Lemma n7.4. -/
theorem component_types_in_pair (htypes : H.VTypePathRestriction)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x)
    (hnonempty : ∃i,H.OccursIn D i)
    (hthree : ∀r,¬(H.OccursIn D r ∧ H.OccursIn D (r+1) ∧ H.OccursIn D (r+2))) :
    ∃r : Fin 7,∀v∈D,∀i,H.IsVVertex i v → i=r ∨ i=r+1 := by
  obtain ⟨i,hi⟩ := hnonempty
  obtain ⟨r,hir,hclosed⟩ := type_pair_closed (H.OccursIn D) hthree i hi
  have hall := types_closed_on_connected htypes D hD hout
    (fun j => j=r∨j=r+1) hclosed hi hir
  exact ⟨r,fun v hv j hj => hall j ⟨v,hv,hj⟩⟩

theorem component_types_in_pair_of_admissible
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x)
    (hnonempty : ∃i,H.OccursIn D i) :
    ∃r : Fin 7,∀v∈D,∀i,H.IsVVertex i v → i=r ∨ i=r+1 := by
  apply component_types_in_pair (H.vTypePathRestriction hG hT hmax) D hD hout hnonempty
  intro r hr
  obtain ⟨⟨a,_,ha⟩,⟨b,_,hb⟩,c,_,hc⟩ := hr
  exact no_three_consecutive_V ha hb hc hG hT hmax (H.noVConfinement hG hT hmax)
    (H.nonVNearPathObstruction hG hT hmax) (H.vTypePathRestriction hG hT hmax)

theorem component_type_cases
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x)
    (hnonempty : ∃i,H.OccursIn D i) :
    (∃t,H.OccursIn D t ∧ ∀v∈D,∀i,H.IsVVertex i v → i=t) ∨
    (∃t,H.OccursIn D t ∧ H.OccursIn D (t+1) ∧
      ∀v∈D,∀i,H.IsVVertex i v → i=t ∨ i=t+1) := by
  classical
  obtain ⟨r,hr⟩ := component_types_in_pair_of_admissible hG hT hmax D hD hout hnonempty
  by_cases h0 : H.OccursIn D r
  · by_cases h1 : H.OccursIn D (r+1)
    · exact Or.inr ⟨r,h0,h1,hr⟩
    · refine Or.inl ⟨r,h0,?_⟩
      intro v hv i hi
      rcases hr v hv i hi with hh | hh
      · exact hh
      · exact (h1 ⟨v,hv,hh ▸ hi⟩).elim
  · have h1 : H.OccursIn D (r+1) := by
      obtain ⟨i,v,hv,hi⟩ := hnonempty
      rcases hr v hv i hi with hh | hh
      · exact (h0 ⟨v,hv,hh ▸ hi⟩).elim
      · exact ⟨v,hv,hh ▸ hi⟩
    refine Or.inl ⟨r+1,h1,?_⟩
    intro v hv i hi
    rcases hr v hv i hi with hh | hh
    · exact (h0 ⟨v,hv,hh ▸ hi⟩).elim
    · exact hh

end HeptagramBagSystem
end TwoP3
