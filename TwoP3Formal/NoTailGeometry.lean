import TwoP3Formal.HeptagramSystems

/-! Finite seven-index geometry used in the unbounded no-tail argument. -/
namespace TwoP3
open SimpleGraph

def HeptaNear (i j : Fin 7) : Prop :=
  j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2

def HeptaOpposite (i j : Fin 7) : Prop := j = i + 3 ∨ i = j + 3

instance (i j : Fin 7) : Decidable (HeptaNear i j) := by unfold HeptaNear; infer_instance
instance (i j : Fin 7) : Decidable (HeptaOpposite i j) := by unfold HeptaOpposite; infer_instance

theorem HeptaNear.ne : ∀ {i j : Fin 7}, HeptaNear i j → i ≠ j := by decide
theorem HeptaOpposite.ne : ∀ {i j : Fin 7}, HeptaOpposite i j → i ≠ j := by decide
theorem HeptaNear.symm : ∀ {i j : Fin 7}, HeptaNear i j → HeptaNear j i := by decide
theorem HeptaOpposite.symm : ∀ {i j : Fin 7}, HeptaOpposite i j → HeptaOpposite j i := by decide

private theorem common_neighbor_indices : ∀ i j k : Fin 7,
    HeptaOpposite i j → HeptaNear i k → HeptaNear j k →
    ∃ r, ((i = r - 2 ∧ j = r + 2) ∨ (j = r - 2 ∧ i = r + 2)) ∧
      (k = r - 3 ∨ k = r ∨ k = r + 3) := by
  decide +kernel

theorem FullHeptagram.common_neighbor_of_opposite {V : Type*}
    {G : SimpleGraph V} {b : V → Fin 7} (h : FullHeptagram G b)
    (a c : V) (k : Fin 7) (hac : HeptaOpposite (b a) (b c))
    (hak : HeptaNear (b a) k) (hck : HeptaNear (b c) k) :
    ∃ w, b w = k ∧ G.Adj a w ∧ G.Adj c w := by
  obtain ⟨r, hr, hk⟩ := common_neighbor_indices (b a) (b c) k hac hak hck
  rcases hr with ⟨ha, hc⟩ | ⟨hc, ha⟩
  · exact h.common_neighbor r k hk a c ha hc
  · obtain ⟨w, hw, hcw, haw⟩ := h.common_neighbor r k hk c a hc ha
    exact ⟨w, hw, haw, hcw⟩

end TwoP3
