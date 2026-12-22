import TwoP3Formal.NoTailPatternCommon
import TwoP3Formal.NoTailPatternEven0
import TwoP3Formal.NoTailPatternEven1
import TwoP3Formal.NoTailPatternEven2
import TwoP3Formal.NoTailPatternEven3
import TwoP3Formal.NoTailPatternEven4
import TwoP3Formal.NoTailPatternEven5
import TwoP3Formal.NoTailPatternEven6

/-! Fixed seven-index certificates used by the arbitrary-length path proof. -/
namespace TwoP3

/-- For an even path, the two consecutive endpoint label sets force a forbidden
closure or have the label shape of a tail in one orientation. -/
theorem hepta_even_witness (A B : Finset (Fin 7)) (ex : Fin 7)
    (hA : HeptaConsecutiveSet A) (hB : HeptaConsecutiveSet B)
    (hU : ¬HeptaConsecutiveSet (A ∪ B)) :
    ∃ w : HeptaEvenWitness, w.Valid A B ex := by
  fin_cases ex
  · exact hepta_even_witness_0 A B hA hB hU
  · exact hepta_even_witness_1 A B hA hB hU
  · exact hepta_even_witness_2 A B hA hB hU
  · exact hepta_even_witness_3 A B hA hB hU
  · exact hepta_even_witness_4 A B hA hB hU
  · exact hepta_even_witness_5 A B hA hB hU
  · exact hepta_even_witness_6 A B hA hB hU

end TwoP3
