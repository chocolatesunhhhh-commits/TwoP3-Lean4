import TwoP3Formal.HeptagramAxioms

namespace TwoP3
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {b : V → Fin 7}

/-- A complete first pair connects four successively linked bags. -/
theorem four_bags_connected_of_complete_first
    (hs : Function.Surjective b) (i j k l : Fin 7)
    (hc : BagsComplete G b i j) (hjk : BagsLinked G b j k)
    (hkl : BagsLinked G b k l) :
    (G.induce {v | b v = i ∨ b v = j ∨ b v = k ∨ b v = l}).Connected := by
  let S : Set V := {v | b v = i ∨ b v = j ∨ b v = k ∨ b v = l}
  obtain ⟨a, ha⟩ := hs i
  obtain ⟨c, hca⟩ := hs j
  let a' : S := ⟨a, Or.inl ha⟩
  let c' : S := ⟨c, Or.inr (Or.inl hca)⟩
  have hfirst (v : S) (hv : b v = i) : (G.induce S).Reachable v a' :=
    (show (G.induce S).Adj v c' from hc v c hv hca).reachable.trans
      (show (G.induce S).Adj c' a' from (hc a c ha hca).symm).reachable
  have hsecond (v : S) (hv : b v = j) : (G.induce S).Reachable v a' :=
    (show (G.induce S).Adj v a' from (hc a v ha hv).symm).reachable
  have hthird (v : S) (hv : b v = k) : (G.induce S).Reachable v a' := by
    obtain ⟨u, hu, huv⟩ := hjk.2 v hv
    let u' : S := ⟨u, Or.inr (Or.inl hu)⟩
    exact (show (G.induce S).Adj v u' from huv.symm).reachable.trans
      (hsecond u' hu)
  have hfourth (v : S) (hv : b v = l) : (G.induce S).Reachable v a' := by
    obtain ⟨u, hu, huv⟩ := hkl.2 v hv
    let u' : S := ⟨u, Or.inr (Or.inr (Or.inl hu))⟩
    exact (show (G.induce S).Adj v u' from huv.symm).reachable.trans
      (hthird u' hu)
  have hall (v : S) : (G.induce S).Reachable v a' := by
    rcases v.property with hv | hv | hv | hv
    · exact hfirst v hv
    · exact hsecond v hv
    · exact hthird v hv
    · exact hfourth v hv
  letI : Nonempty S := ⟨a'⟩
  exact ⟨fun u v => (hall u).trans (hall v).symm⟩

/-- Every four consecutive bags of a heptagram induce a connected graph. -/
theorem FullHeptagram.four_consecutive_connected
    (h : FullHeptagram G b) (i : Fin 7) :
    (G.induce {v | b v = i ∨ b v = i + 1 ∨ b v = i + 2 ∨ b v = i + 3}).Connected := by
  rcases h.complete_consecutive_or_two_later i with hc | hc
  · apply four_bags_connected_of_complete_first h.bag_surjective _ _ _ _ hc
    · simpa [add_assoc] using h.linked_consecutive (i + 1)
    · simpa [add_assoc] using h.linked_consecutive (i + 2)
  · have hr := four_bags_connected_of_complete_first h.bag_surjective
      (i + 3) (i + 2) (i + 1) i hc.symm
      (by simpa [add_assoc] using (h.linked_consecutive (i + 1)).symm)
      (h.linked_consecutive i).symm
    have he : {v | b v = i + 3 ∨ b v = i + 2 ∨ b v = i + 1 ∨ b v = i} =
        {v | b v = i ∨ b v = i + 1 ∨ b v = i + 2 ∨ b v = i + 3} := by
      ext v
      simp only [Set.mem_setOf_eq]
      tauto
    rwa [he] at hr

end TwoP3
