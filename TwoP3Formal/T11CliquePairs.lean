import TwoP3Formal.BasicGraphs

/-!
# Two clique attachment sets in `T11`

A kernel-checked finite lemma used in the connected-attachment argument. If the
union of two cliques is not a clique, suitable opposite exclusive vertices have
both a two-edge closure and a three-edge closure outside the union. This checks
only the fixed eleven-vertex graph and is later applied to paths of arbitrary
length in arbitrary graphs.
-/
namespace TwoP3
open SimpleGraph

set_option maxHeartbeats 0 in
private def t11Cliques : Fin 67 → Finset (Fin 11) :=
  ![∅, {0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}, {10}, {0, 3}, {0, 4}, {0, 5}, {0, 6}, {0, 7}, {0, 8}, {1, 4}, {1, 5}, {1, 6}, {1, 7}, {1, 8}, {1, 9}, {2, 5}, {2, 6}, {2, 7}, {2, 8}, {2, 9}, {2, 10}, {3, 6}, {3, 7}, {3, 8}, {3, 9}, {3, 10}, {4, 7}, {4, 8}, {4, 9}, {4, 10}, {5, 8}, {5, 9}, {5, 10}, {6, 9}, {6, 10}, {7, 10}, {0, 3, 6}, {0, 3, 7}, {0, 3, 8}, {0, 4, 7}, {0, 4, 8}, {0, 5, 8}, {1, 4, 7}, {1, 4, 8}, {1, 4, 9}, {1, 5, 8}, {1, 5, 9}, {1, 6, 9}, {2, 5, 8}, {2, 5, 9}, {2, 5, 10}, {2, 6, 9}, {2, 6, 10}, {2, 7, 10}, {3, 6, 9}, {3, 6, 10}, {3, 7, 10}, {4, 7, 10}]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11Cliques_complete :
    ∀ s : Finset (Fin 11), T11.IsClique (s : Set (Fin 11)) →
      ∃ i, s = t11Cliques i := by
  decide +kernel

/-- An explicit choice of the two ends and both exterior closures. -/
structure T11CliquePairWitness where
  a : Fin 11
  b : Fin 11
  c : Fin 11
  d : Fin 11
  e : Fin 11

/-- The two closure paths are `a-c-b` and `a-d-e-b`. -/
def T11CliquePairWitness.Valid (A B : Finset (Fin 11))
    (w : T11CliquePairWitness) : Prop :=
  w.a ∈ A ∧ w.a ∉ B ∧ w.b ∈ B ∧ w.b ∉ A ∧
  ¬T11.Adj w.a w.b ∧
  w.c ∉ A ∧ w.c ∉ B ∧ w.d ∉ A ∧ w.d ∉ B ∧ w.e ∉ A ∧ w.e ∉ B ∧
  T11.Adj w.a w.c ∧ T11.Adj w.b w.c ∧
  T11.Adj w.a w.d ∧ T11.Adj w.d w.e ∧ T11.Adj w.e w.b ∧
  ¬T11.Adj w.a w.e ∧ ¬T11.Adj w.d w.b

instance t11CliquePairWitnessDecidable (A B : Finset (Fin 11)) (w : T11CliquePairWitness) : Decidable (w.Valid A B) := by
  unfold T11CliquePairWitness.Valid
  infer_instance

private def t11PairWitness_0 : T11CliquePairWitness := ⟨0, 1, 4, 3, 9⟩
private def t11PairWitness_1 : T11CliquePairWitness := ⟨0, 2, 5, 3, 9⟩
private def t11PairWitness_2 : T11CliquePairWitness := ⟨0, 9, 3, 7, 1⟩
private def t11PairWitness_3 : T11CliquePairWitness := ⟨0, 10, 3, 8, 2⟩
private def t11PairWitness_4 : T11CliquePairWitness := ⟨0, 1, 5, 3, 9⟩
private def t11PairWitness_5 : T11CliquePairWitness := ⟨0, 9, 3, 7, 2⟩
private def t11PairWitness_6 : T11CliquePairWitness := ⟨0, 2, 6, 3, 9⟩
private def t11PairWitness_7 : T11CliquePairWitness := ⟨0, 2, 5, 3, 10⟩
private def t11PairWitness_8 : T11CliquePairWitness := ⟨0, 9, 4, 7, 1⟩
private def t11PairWitness_9 : T11CliquePairWitness := ⟨0, 10, 4, 8, 2⟩
private def t11PairWitness_10 : T11CliquePairWitness := ⟨0, 2, 6, 3, 10⟩
private def t11PairWitness_11 : T11CliquePairWitness := ⟨1, 0, 4, 9, 3⟩
private def t11PairWitness_12 : T11CliquePairWitness := ⟨1, 2, 5, 4, 10⟩
private def t11PairWitness_13 : T11CliquePairWitness := ⟨1, 3, 6, 4, 0⟩
private def t11PairWitness_14 : T11CliquePairWitness := ⟨1, 10, 4, 8, 2⟩
private def t11PairWitness_15 : T11CliquePairWitness := ⟨1, 3, 6, 4, 10⟩
private def t11PairWitness_16 : T11CliquePairWitness := ⟨1, 0, 5, 9, 3⟩
private def t11PairWitness_17 : T11CliquePairWitness := ⟨1, 2, 6, 4, 10⟩
private def t11PairWitness_18 : T11CliquePairWitness := ⟨1, 10, 4, 8, 3⟩
private def t11PairWitness_19 : T11CliquePairWitness := ⟨1, 3, 7, 4, 0⟩
private def t11PairWitness_20 : T11CliquePairWitness := ⟨1, 10, 5, 8, 2⟩
private def t11PairWitness_21 : T11CliquePairWitness := ⟨1, 3, 7, 4, 10⟩
private def t11PairWitness_22 : T11CliquePairWitness := ⟨2, 0, 5, 9, 3⟩
private def t11PairWitness_23 : T11CliquePairWitness := ⟨2, 1, 5, 10, 4⟩
private def t11PairWitness_24 : T11CliquePairWitness := ⟨2, 3, 6, 5, 0⟩
private def t11PairWitness_25 : T11CliquePairWitness := ⟨2, 4, 7, 5, 0⟩
private def t11PairWitness_26 : T11CliquePairWitness := ⟨2, 0, 5, 9, 4⟩
private def t11PairWitness_27 : T11CliquePairWitness := ⟨2, 0, 6, 9, 3⟩
private def t11PairWitness_28 : T11CliquePairWitness := ⟨2, 1, 6, 10, 4⟩
private def t11PairWitness_29 : T11CliquePairWitness := ⟨2, 3, 7, 5, 0⟩
private def t11PairWitness_30 : T11CliquePairWitness := ⟨2, 4, 8, 5, 0⟩
private def t11PairWitness_31 : T11CliquePairWitness := ⟨3, 1, 6, 0, 4⟩
private def t11PairWitness_32 : T11CliquePairWitness := ⟨3, 2, 6, 0, 5⟩
private def t11PairWitness_33 : T11CliquePairWitness := ⟨3, 4, 0, 6, 1⟩
private def t11PairWitness_34 : T11CliquePairWitness := ⟨3, 5, 0, 6, 1⟩
private def t11PairWitness_35 : T11CliquePairWitness := ⟨3, 4, 7, 6, 1⟩
private def t11PairWitness_36 : T11CliquePairWitness := ⟨3, 5, 8, 6, 1⟩
private def t11PairWitness_37 : T11CliquePairWitness := ⟨3, 1, 6, 0, 5⟩
private def t11PairWitness_38 : T11CliquePairWitness := ⟨3, 1, 7, 0, 4⟩
private def t11PairWitness_39 : T11CliquePairWitness := ⟨3, 2, 7, 0, 5⟩
private def t11PairWitness_40 : T11CliquePairWitness := ⟨3, 4, 8, 6, 1⟩
private def t11PairWitness_41 : T11CliquePairWitness := ⟨3, 5, 9, 6, 1⟩
private def t11PairWitness_42 : T11CliquePairWitness := ⟨4, 2, 7, 0, 5⟩
private def t11PairWitness_43 : T11CliquePairWitness := ⟨4, 3, 0, 1, 6⟩
private def t11PairWitness_44 : T11CliquePairWitness := ⟨4, 5, 0, 7, 2⟩
private def t11PairWitness_45 : T11CliquePairWitness := ⟨4, 6, 0, 7, 2⟩
private def t11PairWitness_46 : T11CliquePairWitness := ⟨4, 3, 7, 1, 6⟩
private def t11PairWitness_47 : T11CliquePairWitness := ⟨4, 5, 1, 7, 2⟩
private def t11PairWitness_48 : T11CliquePairWitness := ⟨4, 6, 1, 7, 2⟩
private def t11PairWitness_49 : T11CliquePairWitness := ⟨4, 2, 7, 0, 6⟩
private def t11PairWitness_50 : T11CliquePairWitness := ⟨4, 2, 8, 0, 5⟩
private def t11PairWitness_51 : T11CliquePairWitness := ⟨4, 3, 8, 1, 6⟩
private def t11PairWitness_52 : T11CliquePairWitness := ⟨5, 3, 0, 1, 6⟩
private def t11PairWitness_53 : T11CliquePairWitness := ⟨5, 4, 0, 2, 7⟩
private def t11PairWitness_54 : T11CliquePairWitness := ⟨5, 6, 0, 8, 3⟩
private def t11PairWitness_55 : T11CliquePairWitness := ⟨5, 7, 0, 8, 3⟩
private def t11PairWitness_56 : T11CliquePairWitness := ⟨5, 3, 8, 1, 6⟩
private def t11PairWitness_57 : T11CliquePairWitness := ⟨5, 4, 1, 2, 7⟩
private def t11PairWitness_58 : T11CliquePairWitness := ⟨5, 6, 1, 8, 3⟩
private def t11PairWitness_59 : T11CliquePairWitness := ⟨5, 7, 1, 8, 3⟩
private def t11PairWitness_60 : T11CliquePairWitness := ⟨5, 3, 0, 1, 7⟩
private def t11PairWitness_61 : T11CliquePairWitness := ⟨5, 3, 8, 1, 7⟩
private def t11PairWitness_62 : T11CliquePairWitness := ⟨5, 3, 9, 1, 6⟩
private def t11PairWitness_63 : T11CliquePairWitness := ⟨6, 4, 0, 2, 7⟩
private def t11PairWitness_64 : T11CliquePairWitness := ⟨6, 5, 0, 3, 8⟩
private def t11PairWitness_65 : T11CliquePairWitness := ⟨6, 7, 0, 9, 4⟩
private def t11PairWitness_66 : T11CliquePairWitness := ⟨6, 8, 0, 9, 4⟩
private def t11PairWitness_67 : T11CliquePairWitness := ⟨6, 4, 1, 2, 7⟩
private def t11PairWitness_68 : T11CliquePairWitness := ⟨6, 5, 1, 3, 8⟩
private def t11PairWitness_69 : T11CliquePairWitness := ⟨6, 7, 1, 9, 4⟩
private def t11PairWitness_70 : T11CliquePairWitness := ⟨6, 8, 1, 9, 4⟩
private def t11PairWitness_71 : T11CliquePairWitness := ⟨6, 4, 0, 2, 8⟩
private def t11PairWitness_72 : T11CliquePairWitness := ⟨6, 4, 1, 2, 8⟩
private def t11PairWitness_73 : T11CliquePairWitness := ⟨7, 5, 0, 3, 8⟩
private def t11PairWitness_74 : T11CliquePairWitness := ⟨7, 6, 0, 4, 9⟩
private def t11PairWitness_75 : T11CliquePairWitness := ⟨7, 8, 0, 10, 5⟩
private def t11PairWitness_76 : T11CliquePairWitness := ⟨7, 9, 1, 0, 5⟩
private def t11PairWitness_77 : T11CliquePairWitness := ⟨7, 5, 1, 3, 8⟩
private def t11PairWitness_78 : T11CliquePairWitness := ⟨7, 6, 1, 4, 9⟩
private def t11PairWitness_79 : T11CliquePairWitness := ⟨7, 8, 1, 10, 5⟩
private def t11PairWitness_80 : T11CliquePairWitness := ⟨7, 9, 2, 0, 5⟩
private def t11PairWitness_81 : T11CliquePairWitness := ⟨7, 5, 0, 3, 9⟩
private def t11PairWitness_82 : T11CliquePairWitness := ⟨7, 5, 1, 3, 9⟩
private def t11PairWitness_83 : T11CliquePairWitness := ⟨8, 6, 0, 4, 9⟩
private def t11PairWitness_84 : T11CliquePairWitness := ⟨8, 7, 0, 5, 10⟩
private def t11PairWitness_85 : T11CliquePairWitness := ⟨8, 9, 1, 0, 6⟩
private def t11PairWitness_86 : T11CliquePairWitness := ⟨8, 10, 2, 0, 6⟩
private def t11PairWitness_87 : T11CliquePairWitness := ⟨8, 6, 1, 4, 9⟩
private def t11PairWitness_88 : T11CliquePairWitness := ⟨8, 7, 1, 5, 10⟩
private def t11PairWitness_89 : T11CliquePairWitness := ⟨8, 9, 2, 0, 6⟩
private def t11PairWitness_90 : T11CliquePairWitness := ⟨8, 10, 3, 0, 6⟩
private def t11PairWitness_91 : T11CliquePairWitness := ⟨8, 6, 0, 4, 10⟩
private def t11PairWitness_92 : T11CliquePairWitness := ⟨9, 0, 3, 1, 7⟩
private def t11PairWitness_93 : T11CliquePairWitness := ⟨9, 7, 1, 5, 0⟩
private def t11PairWitness_94 : T11CliquePairWitness := ⟨9, 8, 1, 6, 0⟩
private def t11PairWitness_95 : T11CliquePairWitness := ⟨9, 10, 2, 1, 7⟩
private def t11PairWitness_96 : T11CliquePairWitness := ⟨9, 0, 4, 1, 7⟩
private def t11PairWitness_97 : T11CliquePairWitness := ⟨9, 0, 3, 1, 8⟩
private def t11PairWitness_98 : T11CliquePairWitness := ⟨9, 7, 2, 5, 0⟩
private def t11PairWitness_99 : T11CliquePairWitness := ⟨9, 8, 2, 6, 0⟩
private def t11PairWitness_100 : T11CliquePairWitness := ⟨9, 10, 3, 1, 7⟩
private def t11PairWitness_101 : T11CliquePairWitness := ⟨9, 0, 4, 1, 8⟩
private def t11PairWitness_102 : T11CliquePairWitness := ⟨10, 0, 3, 2, 8⟩
private def t11PairWitness_103 : T11CliquePairWitness := ⟨10, 1, 4, 2, 8⟩
private def t11PairWitness_104 : T11CliquePairWitness := ⟨10, 8, 2, 6, 0⟩
private def t11PairWitness_105 : T11CliquePairWitness := ⟨10, 9, 2, 7, 1⟩
private def t11PairWitness_106 : T11CliquePairWitness := ⟨10, 0, 4, 2, 8⟩
private def t11PairWitness_107 : T11CliquePairWitness := ⟨10, 8, 2, 6, 1⟩
private def t11PairWitness_108 : T11CliquePairWitness := ⟨10, 1, 5, 2, 8⟩
private def t11PairWitness_109 : T11CliquePairWitness := ⟨10, 1, 4, 2, 9⟩
private def t11PairWitness_110 : T11CliquePairWitness := ⟨10, 8, 3, 6, 0⟩
private def t11PairWitness_111 : T11CliquePairWitness := ⟨10, 9, 3, 7, 1⟩
private def t11PairWitness_112 : T11CliquePairWitness := ⟨10, 1, 5, 2, 9⟩
private def t11PairWitness_113 : T11CliquePairWitness := ⟨3, 1, 6, 10, 4⟩
private def t11PairWitness_114 : T11CliquePairWitness := ⟨0, 2, 5, 4, 9⟩
private def t11PairWitness_115 : T11CliquePairWitness := ⟨3, 1, 6, 10, 5⟩
private def t11PairWitness_116 : T11CliquePairWitness := ⟨3, 1, 7, 10, 4⟩
private def t11PairWitness_117 : T11CliquePairWitness := ⟨0, 9, 4, 7, 2⟩
private def t11PairWitness_118 : T11CliquePairWitness := ⟨0, 2, 6, 4, 9⟩
private def t11PairWitness_119 : T11CliquePairWitness := ⟨0, 2, 5, 4, 10⟩
private def t11PairWitness_120 : T11CliquePairWitness := ⟨0, 9, 5, 7, 1⟩
private def t11PairWitness_121 : T11CliquePairWitness := ⟨0, 10, 5, 8, 2⟩
private def t11PairWitness_122 : T11CliquePairWitness := ⟨0, 9, 5, 7, 2⟩
private def t11PairWitness_123 : T11CliquePairWitness := ⟨0, 2, 6, 4, 10⟩
private def t11PairWitness_124 : T11CliquePairWitness := ⟨0, 1, 6, 3, 9⟩
private def t11PairWitness_125 : T11CliquePairWitness := ⟨0, 2, 7, 3, 9⟩
private def t11PairWitness_126 : T11CliquePairWitness := ⟨0, 2, 7, 3, 10⟩
private def t11PairWitness_127 : T11CliquePairWitness := ⟨0, 9, 3, 8, 1⟩
private def t11PairWitness_128 : T11CliquePairWitness := ⟨0, 9, 3, 8, 2⟩
private def t11PairWitness_129 : T11CliquePairWitness := ⟨0, 9, 4, 8, 1⟩
private def t11PairWitness_130 : T11CliquePairWitness := ⟨8, 10, 2, 1, 6⟩
private def t11PairWitness_131 : T11CliquePairWitness := ⟨1, 3, 6, 5, 0⟩
private def t11PairWitness_132 : T11CliquePairWitness := ⟨1, 3, 6, 5, 10⟩
private def t11PairWitness_133 : T11CliquePairWitness := ⟨1, 0, 6, 9, 3⟩
private def t11PairWitness_134 : T11CliquePairWitness := ⟨1, 10, 5, 8, 3⟩
private def t11PairWitness_135 : T11CliquePairWitness := ⟨1, 3, 7, 5, 0⟩
private def t11PairWitness_136 : T11CliquePairWitness := ⟨1, 10, 6, 8, 2⟩
private def t11PairWitness_137 : T11CliquePairWitness := ⟨1, 3, 7, 5, 10⟩
private def t11PairWitness_138 : T11CliquePairWitness := ⟨1, 10, 6, 8, 3⟩
private def t11PairWitness_139 : T11CliquePairWitness := ⟨1, 2, 7, 4, 10⟩
private def t11PairWitness_140 : T11CliquePairWitness := ⟨1, 3, 8, 4, 0⟩
private def t11PairWitness_141 : T11CliquePairWitness := ⟨1, 3, 8, 4, 10⟩
private def t11PairWitness_142 : T11CliquePairWitness := ⟨1, 10, 4, 9, 2⟩
private def t11PairWitness_143 : T11CliquePairWitness := ⟨1, 10, 4, 9, 3⟩
private def t11PairWitness_144 : T11CliquePairWitness := ⟨1, 10, 5, 9, 2⟩
private def t11PairWitness_145 : T11CliquePairWitness := ⟨9, 0, 3, 2, 7⟩
private def t11PairWitness_146 : T11CliquePairWitness := ⟨9, 0, 3, 2, 8⟩
private def t11PairWitness_147 : T11CliquePairWitness := ⟨2, 4, 7, 6, 0⟩
private def t11PairWitness_148 : T11CliquePairWitness := ⟨2, 0, 6, 9, 4⟩
private def t11PairWitness_149 : T11CliquePairWitness := ⟨2, 0, 7, 9, 3⟩
private def t11PairWitness_150 : T11CliquePairWitness := ⟨2, 1, 7, 10, 4⟩
private def t11PairWitness_151 : T11CliquePairWitness := ⟨2, 4, 8, 6, 0⟩
private def t11PairWitness_152 : T11CliquePairWitness := ⟨2, 0, 7, 9, 4⟩
private def t11PairWitness_153 : T11CliquePairWitness := ⟨2, 3, 8, 5, 0⟩
private def t11PairWitness_154 : T11CliquePairWitness := ⟨2, 4, 9, 5, 0⟩
private def t11PairWitness_155 : T11CliquePairWitness := ⟨2, 0, 5, 10, 3⟩
private def t11PairWitness_156 : T11CliquePairWitness := ⟨2, 0, 5, 10, 4⟩
private def t11PairWitness_157 : T11CliquePairWitness := ⟨2, 0, 6, 10, 3⟩
private def t11PairWitness_158 : T11CliquePairWitness := ⟨10, 1, 4, 3, 8⟩
private def t11PairWitness_159 : T11CliquePairWitness := ⟨10, 1, 4, 3, 9⟩
private def t11PairWitness_160 : T11CliquePairWitness := ⟨3, 5, 0, 7, 1⟩
private def t11PairWitness_161 : T11CliquePairWitness := ⟨3, 5, 8, 7, 1⟩
private def t11PairWitness_162 : T11CliquePairWitness := ⟨3, 1, 7, 0, 5⟩
private def t11PairWitness_163 : T11CliquePairWitness := ⟨3, 1, 8, 0, 4⟩
private def t11PairWitness_164 : T11CliquePairWitness := ⟨3, 2, 8, 0, 5⟩
private def t11PairWitness_165 : T11CliquePairWitness := ⟨3, 5, 9, 7, 1⟩
private def t11PairWitness_166 : T11CliquePairWitness := ⟨3, 1, 8, 0, 5⟩
private def t11PairWitness_167 : T11CliquePairWitness := ⟨3, 4, 9, 6, 1⟩
private def t11PairWitness_168 : T11CliquePairWitness := ⟨3, 5, 10, 6, 1⟩
private def t11PairWitness_169 : T11CliquePairWitness := ⟨4, 6, 0, 8, 2⟩
private def t11PairWitness_170 : T11CliquePairWitness := ⟨4, 6, 1, 8, 2⟩
private def t11PairWitness_171 : T11CliquePairWitness := ⟨4, 2, 8, 0, 6⟩
private def t11PairWitness_172 : T11CliquePairWitness := ⟨4, 2, 9, 0, 5⟩
private def t11PairWitness_173 : T11CliquePairWitness := ⟨4, 3, 9, 1, 6⟩
private def t11PairWitness_174 : T11CliquePairWitness := ⟨4, 2, 9, 0, 6⟩
private def t11PairWitness_175 : T11CliquePairWitness := ⟨5, 7, 0, 9, 3⟩
private def t11PairWitness_176 : T11CliquePairWitness := ⟨5, 7, 1, 9, 3⟩
private def t11PairWitness_177 : T11CliquePairWitness := ⟨5, 3, 9, 1, 7⟩
private def t11PairWitness_178 : T11CliquePairWitness := ⟨5, 3, 10, 1, 6⟩
private def t11PairWitness_179 : T11CliquePairWitness := ⟨6, 8, 0, 10, 4⟩
private def t11PairWitness_180 : T11CliquePairWitness := ⟨6, 8, 1, 10, 4⟩
private def t11PairWitness_181 : T11CliquePairWitness := ⟨3, 1, 7, 10, 5⟩
private def t11PairWitness_182 : T11CliquePairWitness := ⟨3, 1, 8, 10, 4⟩
private def t11PairWitness_183 : T11CliquePairWitness := ⟨0, 2, 7, 4, 9⟩
private def t11PairWitness_184 : T11CliquePairWitness := ⟨3, 1, 8, 10, 5⟩
private def t11PairWitness_185 : T11CliquePairWitness := ⟨0, 2, 7, 4, 10⟩
private def t11PairWitness_186 : T11CliquePairWitness := ⟨0, 9, 4, 8, 2⟩
private def t11PairWitness_187 : T11CliquePairWitness := ⟨0, 9, 5, 8, 1⟩
private def t11PairWitness_188 : T11CliquePairWitness := ⟨0, 9, 5, 8, 2⟩
private def t11PairWitness_189 : T11CliquePairWitness := ⟨1, 3, 8, 5, 0⟩
private def t11PairWitness_190 : T11CliquePairWitness := ⟨1, 3, 8, 5, 10⟩
private def t11PairWitness_191 : T11CliquePairWitness := ⟨1, 10, 5, 9, 3⟩
private def t11PairWitness_192 : T11CliquePairWitness := ⟨1, 10, 6, 9, 2⟩
private def t11PairWitness_193 : T11CliquePairWitness := ⟨1, 10, 6, 9, 3⟩
private def t11PairWitness_194 : T11CliquePairWitness := ⟨4, 5, 8, 7, 2⟩
private def t11PairWitness_195 : T11CliquePairWitness := ⟨4, 6, 10, 7, 2⟩
private def t11PairWitness_196 : T11CliquePairWitness := ⟨4, 5, 10, 7, 2⟩
private def t11PairWitness_197 : T11CliquePairWitness := ⟨5, 4, 8, 2, 7⟩
private def t11PairWitness_198 : T11CliquePairWitness := ⟨5, 6, 2, 8, 3⟩
private def t11PairWitness_199 : T11CliquePairWitness := ⟨5, 7, 2, 8, 3⟩
private def t11PairWitness_200 : T11CliquePairWitness := ⟨5, 4, 10, 2, 7⟩
private def t11PairWitness_201 : T11CliquePairWitness := ⟨6, 4, 10, 2, 7⟩
private def t11PairWitness_202 : T11CliquePairWitness := ⟨6, 5, 2, 3, 8⟩
private def t11PairWitness_203 : T11CliquePairWitness := ⟨6, 8, 2, 10, 4⟩
private def t11PairWitness_204 : T11CliquePairWitness := ⟨6, 4, 10, 2, 8⟩
private def t11PairWitness_205 : T11CliquePairWitness := ⟨2, 4, 9, 6, 0⟩
private def t11PairWitness_206 : T11CliquePairWitness := ⟨2, 0, 6, 10, 4⟩
private def t11PairWitness_207 : T11CliquePairWitness := ⟨2, 0, 7, 10, 3⟩
private def t11PairWitness_208 : T11CliquePairWitness := ⟨2, 0, 7, 10, 4⟩
private def t11PairWitness_209 : T11CliquePairWitness := ⟨7, 9, 3, 0, 5⟩
private def t11PairWitness_210 : T11CliquePairWitness := ⟨3, 5, 10, 7, 1⟩

set_option maxHeartbeats 0 in
private def t11PairRow_0 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_0_checked :
    ∀ j, T11.IsClique ((t11Cliques 0 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_0 j).Valid (t11Cliques 0) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_1 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_1, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_2, t11PairWitness_3, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_4, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_5, t11PairWitness_6, t11PairWitness_1, t11PairWitness_1, t11PairWitness_1, t11PairWitness_7, t11PairWitness_1, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_8, t11PairWitness_9, t11PairWitness_0, t11PairWitness_0, t11PairWitness_2, t11PairWitness_3, t11PairWitness_0, t11PairWitness_2, t11PairWitness_3, t11PairWitness_2, t11PairWitness_3, t11PairWitness_3, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_4, t11PairWitness_4, t11PairWitness_5, t11PairWitness_0, t11PairWitness_5, t11PairWitness_5, t11PairWitness_6, t11PairWitness_10, t11PairWitness_6, t11PairWitness_7, t11PairWitness_1, t11PairWitness_1, t11PairWitness_8, t11PairWitness_9, t11PairWitness_9, t11PairWitness_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_1_checked :
    ∀ j, T11.IsClique ((t11Cliques 1 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_1 j).Valid (t11Cliques 1) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_2 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_11, t11PairWitness_0, t11PairWitness_12, t11PairWitness_13, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_14, t11PairWitness_15, t11PairWitness_16, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_17, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_18, t11PairWitness_19, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_20, t11PairWitness_0, t11PairWitness_0, t11PairWitness_14, t11PairWitness_0, t11PairWitness_14, t11PairWitness_14, t11PairWitness_21, t11PairWitness_15, t11PairWitness_15, t11PairWitness_16, t11PairWitness_16, t11PairWitness_11, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_17, t11PairWitness_17, t11PairWitness_18, t11PairWitness_12, t11PairWitness_18, t11PairWitness_18, t11PairWitness_19, t11PairWitness_19, t11PairWitness_13, t11PairWitness_20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_2_checked :
    ∀ j, T11.IsClique ((t11Cliques 2 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_2 j).Valid (t11Cliques 2) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_3 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_22, t11PairWitness_23, t11PairWitness_0, t11PairWitness_24, t11PairWitness_25, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_26, t11PairWitness_22, t11PairWitness_27, t11PairWitness_22, t11PairWitness_22, t11PairWitness_22, t11PairWitness_25, t11PairWitness_28, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_29, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_25, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_26, t11PairWitness_26, t11PairWitness_26, t11PairWitness_22, t11PairWitness_22, t11PairWitness_27, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_28, t11PairWitness_28, t11PairWitness_23, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_29, t11PairWitness_29, t11PairWitness_24, t11PairWitness_30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_3_checked :
    ∀ j, T11.IsClique ((t11Cliques 3 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_3 j).Valid (t11Cliques 3) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_4 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_31, t11PairWitness_32, t11PairWitness_0, t11PairWitness_33, t11PairWitness_34, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_35, t11PairWitness_36, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_37, t11PairWitness_31, t11PairWitness_38, t11PairWitness_31, t11PairWitness_31, t11PairWitness_31, t11PairWitness_34, t11PairWitness_39, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_40, t11PairWitness_35, t11PairWitness_41, t11PairWitness_37, t11PairWitness_37, t11PairWitness_37, t11PairWitness_31, t11PairWitness_31, t11PairWitness_38, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_39, t11PairWitness_39, t11PairWitness_32, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_33]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_4_checked :
    ∀ j, T11.IsClique ((t11Cliques 4 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_4 j).Valid (t11Cliques 4) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_5 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_42, t11PairWitness_43, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_46, t11PairWitness_0, t11PairWitness_47, t11PairWitness_48, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_49, t11PairWitness_42, t11PairWitness_50, t11PairWitness_42, t11PairWitness_42, t11PairWitness_42, t11PairWitness_45, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_44, t11PairWitness_44, t11PairWitness_44, t11PairWitness_45, t11PairWitness_45, t11PairWitness_0, t11PairWitness_48, t11PairWitness_51, t11PairWitness_46, t11PairWitness_0, t11PairWitness_0, t11PairWitness_47, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_44, t11PairWitness_44, t11PairWitness_45, t11PairWitness_49, t11PairWitness_49, t11PairWitness_49, t11PairWitness_42, t11PairWitness_42, t11PairWitness_50, t11PairWitness_45, t11PairWitness_45, t11PairWitness_43, t11PairWitness_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_5_checked :
    ∀ j, T11.IsClique ((t11Cliques 5 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_5 j).Valid (t11Cliques 5) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_6 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_52, t11PairWitness_53, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_56, t11PairWitness_57, t11PairWitness_0, t11PairWitness_58, t11PairWitness_59, t11PairWitness_0, t11PairWitness_53, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_60, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_55, t11PairWitness_53, t11PairWitness_53, t11PairWitness_53, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_61, t11PairWitness_56, t11PairWitness_62, t11PairWitness_59, t11PairWitness_57, t11PairWitness_0, t11PairWitness_55, t11PairWitness_53, t11PairWitness_53, t11PairWitness_0, t11PairWitness_0, t11PairWitness_54, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_60, t11PairWitness_60, t11PairWitness_52, t11PairWitness_55]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_6_checked :
    ∀ j, T11.IsClique ((t11Cliques 6 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_6 j).Valid (t11Cliques 6) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_7 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_63, t11PairWitness_64, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_67, t11PairWitness_68, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_63, t11PairWitness_64, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_0, t11PairWitness_64, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_0, t11PairWitness_0, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_63, t11PairWitness_66, t11PairWitness_64, t11PairWitness_64, t11PairWitness_0, t11PairWitness_0, t11PairWitness_65, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_72, t11PairWitness_67, t11PairWitness_70, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_66, t11PairWitness_64, t11PairWitness_0, t11PairWitness_66, t11PairWitness_64, t11PairWitness_64, t11PairWitness_0, t11PairWitness_0, t11PairWitness_65, t11PairWitness_0, t11PairWitness_0, t11PairWitness_65, t11PairWitness_71]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_7_checked :
    ∀ j, T11.IsClique ((t11Cliques 7 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_7 j).Valid (t11Cliques 7) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_8 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_73, t11PairWitness_74, t11PairWitness_0, t11PairWitness_75, t11PairWitness_76, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_77, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_0, t11PairWitness_73, t11PairWitness_74, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_73, t11PairWitness_74, t11PairWitness_0, t11PairWitness_75, t11PairWitness_76, t11PairWitness_0, t11PairWitness_74, t11PairWitness_0, t11PairWitness_75, t11PairWitness_76, t11PairWitness_0, t11PairWitness_0, t11PairWitness_75, t11PairWitness_76, t11PairWitness_0, t11PairWitness_81, t11PairWitness_73, t11PairWitness_73, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_0, t11PairWitness_79, t11PairWitness_82, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_81, t11PairWitness_73, t11PairWitness_80, t11PairWitness_81, t11PairWitness_73, t11PairWitness_73, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_8_checked :
    ∀ j, T11.IsClique ((t11Cliques 8 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_8 j).Valid (t11Cliques 8) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_9 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_83, t11PairWitness_84, t11PairWitness_0, t11PairWitness_85, t11PairWitness_86, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_83, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_0, t11PairWitness_83, t11PairWitness_84, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_83, t11PairWitness_84, t11PairWitness_0, t11PairWitness_85, t11PairWitness_86, t11PairWitness_84, t11PairWitness_0, t11PairWitness_85, t11PairWitness_86, t11PairWitness_0, t11PairWitness_85, t11PairWitness_86, t11PairWitness_91, t11PairWitness_83, t11PairWitness_86, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_88, t11PairWitness_0, t11PairWitness_0, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_0, t11PairWitness_89, t11PairWitness_91, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_91, t11PairWitness_83, t11PairWitness_90, t11PairWitness_91, t11PairWitness_83, t11PairWitness_86, t11PairWitness_86]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_9_checked :
    ∀ j, T11.IsClique ((t11Cliques 9 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_9 j).Valid (t11Cliques 9) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_10 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_92, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_93, t11PairWitness_94, t11PairWitness_0, t11PairWitness_95, t11PairWitness_96, t11PairWitness_92, t11PairWitness_92, t11PairWitness_92, t11PairWitness_97, t11PairWitness_92, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_93, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_0, t11PairWitness_93, t11PairWitness_94, t11PairWitness_0, t11PairWitness_95, t11PairWitness_93, t11PairWitness_94, t11PairWitness_0, t11PairWitness_95, t11PairWitness_94, t11PairWitness_0, t11PairWitness_95, t11PairWitness_0, t11PairWitness_95, t11PairWitness_93, t11PairWitness_96, t11PairWitness_101, t11PairWitness_96, t11PairWitness_97, t11PairWitness_92, t11PairWitness_92, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_99, t11PairWitness_0, t11PairWitness_0, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_0, t11PairWitness_100, t11PairWitness_93, t11PairWitness_0, t11PairWitness_95, t11PairWitness_93, t11PairWitness_93]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_10_checked :
    ∀ j, T11.IsClique ((t11Cliques 10 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_10 j).Valid (t11Cliques 10) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_11 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_102, t11PairWitness_103, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_104, t11PairWitness_105, t11PairWitness_0, t11PairWitness_106, t11PairWitness_102, t11PairWitness_102, t11PairWitness_102, t11PairWitness_102, t11PairWitness_107, t11PairWitness_108, t11PairWitness_103, t11PairWitness_103, t11PairWitness_103, t11PairWitness_109, t11PairWitness_103, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_104, t11PairWitness_105, t11PairWitness_0, t11PairWitness_0, t11PairWitness_104, t11PairWitness_105, t11PairWitness_0, t11PairWitness_104, t11PairWitness_105, t11PairWitness_0, t11PairWitness_105, t11PairWitness_0, t11PairWitness_0, t11PairWitness_106, t11PairWitness_106, t11PairWitness_107, t11PairWitness_102, t11PairWitness_107, t11PairWitness_107, t11PairWitness_108, t11PairWitness_112, t11PairWitness_108, t11PairWitness_109, t11PairWitness_103, t11PairWitness_103, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_111, t11PairWitness_0, t11PairWitness_0, t11PairWitness_105, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_11_checked :
    ∀ j, T11.IsClique ((t11Cliques 11 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_11 j).Valid (t11Cliques 11) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_12 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_113, t11PairWitness_114, t11PairWitness_0, t11PairWitness_35, t11PairWitness_36, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_8, t11PairWitness_9, t11PairWitness_0, t11PairWitness_35, t11PairWitness_36, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_115, t11PairWitness_113, t11PairWitness_116, t11PairWitness_113, t11PairWitness_113, t11PairWitness_117, t11PairWitness_118, t11PairWitness_114, t11PairWitness_114, t11PairWitness_114, t11PairWitness_119, t11PairWitness_114, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_8, t11PairWitness_9, t11PairWitness_40, t11PairWitness_35, t11PairWitness_120, t11PairWitness_121, t11PairWitness_41, t11PairWitness_8, t11PairWitness_9, t11PairWitness_8, t11PairWitness_9, t11PairWitness_9, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_40, t11PairWitness_35, t11PairWitness_41, t11PairWitness_115, t11PairWitness_115, t11PairWitness_122, t11PairWitness_113, t11PairWitness_117, t11PairWitness_117, t11PairWitness_118, t11PairWitness_123, t11PairWitness_118, t11PairWitness_119, t11PairWitness_114, t11PairWitness_114, t11PairWitness_8, t11PairWitness_9, t11PairWitness_9, t11PairWitness_121]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_12_checked :
    ∀ j, T11.IsClique ((t11Cliques 12 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_12 j).Valid (t11Cliques 12) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_13 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_4, t11PairWitness_1, t11PairWitness_46, t11PairWitness_0, t11PairWitness_47, t11PairWitness_48, t11PairWitness_0, t11PairWitness_0, t11PairWitness_2, t11PairWitness_3, t11PairWitness_46, t11PairWitness_0, t11PairWitness_47, t11PairWitness_48, t11PairWitness_0, t11PairWitness_0, t11PairWitness_4, t11PairWitness_124, t11PairWitness_4, t11PairWitness_4, t11PairWitness_4, t11PairWitness_5, t11PairWitness_6, t11PairWitness_1, t11PairWitness_1, t11PairWitness_1, t11PairWitness_7, t11PairWitness_1, t11PairWitness_48, t11PairWitness_51, t11PairWitness_46, t11PairWitness_120, t11PairWitness_121, t11PairWitness_0, t11PairWitness_0, t11PairWitness_2, t11PairWitness_3, t11PairWitness_47, t11PairWitness_2, t11PairWitness_3, t11PairWitness_2, t11PairWitness_3, t11PairWitness_3, t11PairWitness_48, t11PairWitness_51, t11PairWitness_46, t11PairWitness_0, t11PairWitness_0, t11PairWitness_47, t11PairWitness_4, t11PairWitness_4, t11PairWitness_5, t11PairWitness_124, t11PairWitness_5, t11PairWitness_5, t11PairWitness_6, t11PairWitness_10, t11PairWitness_6, t11PairWitness_7, t11PairWitness_1, t11PairWitness_1, t11PairWitness_120, t11PairWitness_121, t11PairWitness_121, t11PairWitness_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_13_checked :
    ∀ j, T11.IsClique ((t11Cliques 13 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_13 j).Valid (t11Cliques 13) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_14 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_6, t11PairWitness_56, t11PairWitness_57, t11PairWitness_0, t11PairWitness_58, t11PairWitness_59, t11PairWitness_0, t11PairWitness_2, t11PairWitness_3, t11PairWitness_56, t11PairWitness_57, t11PairWitness_0, t11PairWitness_58, t11PairWitness_59, t11PairWitness_0, t11PairWitness_124, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_5, t11PairWitness_6, t11PairWitness_125, t11PairWitness_6, t11PairWitness_6, t11PairWitness_10, t11PairWitness_6, t11PairWitness_61, t11PairWitness_56, t11PairWitness_62, t11PairWitness_8, t11PairWitness_9, t11PairWitness_59, t11PairWitness_57, t11PairWitness_2, t11PairWitness_3, t11PairWitness_0, t11PairWitness_2, t11PairWitness_3, t11PairWitness_2, t11PairWitness_3, t11PairWitness_3, t11PairWitness_61, t11PairWitness_56, t11PairWitness_62, t11PairWitness_59, t11PairWitness_57, t11PairWitness_0, t11PairWitness_124, t11PairWitness_124, t11PairWitness_5, t11PairWitness_0, t11PairWitness_5, t11PairWitness_5, t11PairWitness_6, t11PairWitness_10, t11PairWitness_6, t11PairWitness_126, t11PairWitness_125, t11PairWitness_6, t11PairWitness_8, t11PairWitness_9, t11PairWitness_9, t11PairWitness_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_14_checked :
    ∀ j, T11.IsClique ((t11Cliques 14 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_14 j).Valid (t11Cliques 14) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_15 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_1, t11PairWitness_0, t11PairWitness_67, t11PairWitness_68, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_2, t11PairWitness_3, t11PairWitness_0, t11PairWitness_67, t11PairWitness_68, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_4, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_5, t11PairWitness_125, t11PairWitness_1, t11PairWitness_1, t11PairWitness_1, t11PairWitness_7, t11PairWitness_1, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_8, t11PairWitness_9, t11PairWitness_72, t11PairWitness_67, t11PairWitness_2, t11PairWitness_3, t11PairWitness_70, t11PairWitness_2, t11PairWitness_3, t11PairWitness_2, t11PairWitness_3, t11PairWitness_3, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_72, t11PairWitness_67, t11PairWitness_70, t11PairWitness_4, t11PairWitness_4, t11PairWitness_5, t11PairWitness_0, t11PairWitness_5, t11PairWitness_5, t11PairWitness_125, t11PairWitness_126, t11PairWitness_125, t11PairWitness_7, t11PairWitness_1, t11PairWitness_1, t11PairWitness_8, t11PairWitness_9, t11PairWitness_9, t11PairWitness_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_15_checked :
    ∀ j, T11.IsClique ((t11Cliques 15 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_15 j).Valid (t11Cliques 15) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_16 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_1, t11PairWitness_0, t11PairWitness_0, t11PairWitness_77, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_127, t11PairWitness_3, t11PairWitness_0, t11PairWitness_0, t11PairWitness_77, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_4, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_128, t11PairWitness_6, t11PairWitness_1, t11PairWitness_1, t11PairWitness_1, t11PairWitness_7, t11PairWitness_1, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_129, t11PairWitness_9, t11PairWitness_0, t11PairWitness_79, t11PairWitness_127, t11PairWitness_3, t11PairWitness_82, t11PairWitness_127, t11PairWitness_3, t11PairWitness_127, t11PairWitness_3, t11PairWitness_3, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_0, t11PairWitness_79, t11PairWitness_82, t11PairWitness_4, t11PairWitness_4, t11PairWitness_128, t11PairWitness_0, t11PairWitness_128, t11PairWitness_128, t11PairWitness_6, t11PairWitness_10, t11PairWitness_6, t11PairWitness_7, t11PairWitness_1, t11PairWitness_1, t11PairWitness_129, t11PairWitness_9, t11PairWitness_9, t11PairWitness_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_16_checked :
    ∀ j, T11.IsClique ((t11Cliques 16 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_16 j).Valid (t11Cliques 16) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_17 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_1, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_2, t11PairWitness_130, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_4, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_5, t11PairWitness_6, t11PairWitness_1, t11PairWitness_1, t11PairWitness_1, t11PairWitness_7, t11PairWitness_1, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_8, t11PairWitness_130, t11PairWitness_88, t11PairWitness_0, t11PairWitness_2, t11PairWitness_130, t11PairWitness_0, t11PairWitness_2, t11PairWitness_130, t11PairWitness_2, t11PairWitness_87, t11PairWitness_130, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_88, t11PairWitness_0, t11PairWitness_0, t11PairWitness_4, t11PairWitness_4, t11PairWitness_5, t11PairWitness_0, t11PairWitness_5, t11PairWitness_5, t11PairWitness_6, t11PairWitness_10, t11PairWitness_6, t11PairWitness_7, t11PairWitness_1, t11PairWitness_1, t11PairWitness_8, t11PairWitness_87, t11PairWitness_130, t11PairWitness_130]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_17_checked :
    ∀ j, T11.IsClique ((t11Cliques 17 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_17 j).Valid (t11Cliques 17) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_18 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_16, t11PairWitness_0, t11PairWitness_42, t11PairWitness_131, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_20, t11PairWitness_132, t11PairWitness_16, t11PairWitness_133, t11PairWitness_16, t11PairWitness_16, t11PairWitness_16, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_49, t11PairWitness_42, t11PairWitness_50, t11PairWitness_42, t11PairWitness_42, t11PairWitness_134, t11PairWitness_135, t11PairWitness_131, t11PairWitness_131, t11PairWitness_131, t11PairWitness_131, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_20, t11PairWitness_44, t11PairWitness_44, t11PairWitness_136, t11PairWitness_45, t11PairWitness_20, t11PairWitness_20, t11PairWitness_137, t11PairWitness_132, t11PairWitness_132, t11PairWitness_16, t11PairWitness_16, t11PairWitness_133, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_44, t11PairWitness_44, t11PairWitness_45, t11PairWitness_49, t11PairWitness_49, t11PairWitness_138, t11PairWitness_42, t11PairWitness_134, t11PairWitness_134, t11PairWitness_135, t11PairWitness_135, t11PairWitness_131, t11PairWitness_20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_18_checked :
    ∀ j, T11.IsClique ((t11Cliques 18 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_18 j).Valid (t11Cliques 18) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_19 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_11, t11PairWitness_0, t11PairWitness_17, t11PairWitness_13, t11PairWitness_53, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_0, t11PairWitness_0, t11PairWitness_14, t11PairWitness_15, t11PairWitness_133, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_53, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_0, t11PairWitness_0, t11PairWitness_17, t11PairWitness_139, t11PairWitness_17, t11PairWitness_17, t11PairWitness_17, t11PairWitness_18, t11PairWitness_19, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_55, t11PairWitness_53, t11PairWitness_53, t11PairWitness_136, t11PairWitness_0, t11PairWitness_0, t11PairWitness_14, t11PairWitness_54, t11PairWitness_14, t11PairWitness_14, t11PairWitness_21, t11PairWitness_15, t11PairWitness_15, t11PairWitness_133, t11PairWitness_133, t11PairWitness_11, t11PairWitness_55, t11PairWitness_53, t11PairWitness_53, t11PairWitness_0, t11PairWitness_0, t11PairWitness_54, t11PairWitness_17, t11PairWitness_17, t11PairWitness_18, t11PairWitness_139, t11PairWitness_18, t11PairWitness_18, t11PairWitness_19, t11PairWitness_19, t11PairWitness_13, t11PairWitness_136]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_19_checked :
    ∀ j, T11.IsClique ((t11Cliques 19 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_19 j).Valid (t11Cliques 19) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_20 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_11, t11PairWitness_0, t11PairWitness_12, t11PairWitness_19, t11PairWitness_63, t11PairWitness_64, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_0, t11PairWitness_14, t11PairWitness_21, t11PairWitness_16, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_63, t11PairWitness_64, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_0, t11PairWitness_139, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_18, t11PairWitness_19, t11PairWitness_140, t11PairWitness_19, t11PairWitness_19, t11PairWitness_19, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_20, t11PairWitness_66, t11PairWitness_64, t11PairWitness_14, t11PairWitness_0, t11PairWitness_14, t11PairWitness_14, t11PairWitness_21, t11PairWitness_141, t11PairWitness_21, t11PairWitness_16, t11PairWitness_16, t11PairWitness_11, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_66, t11PairWitness_64, t11PairWitness_0, t11PairWitness_139, t11PairWitness_139, t11PairWitness_18, t11PairWitness_12, t11PairWitness_18, t11PairWitness_18, t11PairWitness_19, t11PairWitness_19, t11PairWitness_140, t11PairWitness_20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_20_checked :
    ∀ j, T11.IsClique ((t11Cliques 20 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_20 j).Valid (t11Cliques 20) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_21 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_11, t11PairWitness_0, t11PairWitness_12, t11PairWitness_13, t11PairWitness_0, t11PairWitness_73, t11PairWitness_74, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_14, t11PairWitness_15, t11PairWitness_16, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_0, t11PairWitness_73, t11PairWitness_74, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_17, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_18, t11PairWitness_140, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_20, t11PairWitness_81, t11PairWitness_73, t11PairWitness_14, t11PairWitness_80, t11PairWitness_14, t11PairWitness_14, t11PairWitness_141, t11PairWitness_15, t11PairWitness_15, t11PairWitness_16, t11PairWitness_16, t11PairWitness_11, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_81, t11PairWitness_73, t11PairWitness_80, t11PairWitness_17, t11PairWitness_17, t11PairWitness_18, t11PairWitness_12, t11PairWitness_18, t11PairWitness_18, t11PairWitness_140, t11PairWitness_140, t11PairWitness_13, t11PairWitness_20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_21_checked :
    ∀ j, T11.IsClique ((t11Cliques 21 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_21 j).Valid (t11Cliques 21) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_22 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_11, t11PairWitness_0, t11PairWitness_12, t11PairWitness_13, t11PairWitness_0, t11PairWitness_0, t11PairWitness_83, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_142, t11PairWitness_15, t11PairWitness_16, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_0, t11PairWitness_0, t11PairWitness_83, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_17, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_143, t11PairWitness_19, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_144, t11PairWitness_0, t11PairWitness_89, t11PairWitness_142, t11PairWitness_91, t11PairWitness_142, t11PairWitness_142, t11PairWitness_21, t11PairWitness_15, t11PairWitness_15, t11PairWitness_16, t11PairWitness_16, t11PairWitness_11, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_0, t11PairWitness_89, t11PairWitness_91, t11PairWitness_17, t11PairWitness_17, t11PairWitness_143, t11PairWitness_12, t11PairWitness_143, t11PairWitness_143, t11PairWitness_19, t11PairWitness_19, t11PairWitness_13, t11PairWitness_144]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_22_checked :
    ∀ j, T11.IsClique ((t11Cliques 22 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_22 j).Valid (t11Cliques 22) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_23 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_145, t11PairWitness_0, t11PairWitness_12, t11PairWitness_13, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_14, t11PairWitness_15, t11PairWitness_145, t11PairWitness_145, t11PairWitness_145, t11PairWitness_146, t11PairWitness_145, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_17, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_18, t11PairWitness_19, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_20, t11PairWitness_99, t11PairWitness_0, t11PairWitness_14, t11PairWitness_0, t11PairWitness_14, t11PairWitness_14, t11PairWitness_21, t11PairWitness_15, t11PairWitness_15, t11PairWitness_146, t11PairWitness_145, t11PairWitness_145, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_99, t11PairWitness_0, t11PairWitness_0, t11PairWitness_17, t11PairWitness_17, t11PairWitness_18, t11PairWitness_12, t11PairWitness_18, t11PairWitness_18, t11PairWitness_19, t11PairWitness_19, t11PairWitness_13, t11PairWitness_20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_23_checked :
    ∀ j, T11.IsClique ((t11Cliques 23 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_23 j).Valid (t11Cliques 23) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_24 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_27, t11PairWitness_28, t11PairWitness_0, t11PairWitness_52, t11PairWitness_147, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_148, t11PairWitness_27, t11PairWitness_27, t11PairWitness_149, t11PairWitness_27, t11PairWitness_27, t11PairWitness_147, t11PairWitness_28, t11PairWitness_150, t11PairWitness_28, t11PairWitness_28, t11PairWitness_28, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_60, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_151, t11PairWitness_147, t11PairWitness_147, t11PairWitness_147, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_152, t11PairWitness_148, t11PairWitness_148, t11PairWitness_27, t11PairWitness_27, t11PairWitness_27, t11PairWitness_151, t11PairWitness_147, t11PairWitness_147, t11PairWitness_28, t11PairWitness_28, t11PairWitness_150, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_60, t11PairWitness_60, t11PairWitness_52, t11PairWitness_151]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_24_checked :
    ∀ j, T11.IsClique ((t11Cliques 24 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_24 j).Valid (t11Cliques 24) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_25 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_22, t11PairWitness_23, t11PairWitness_0, t11PairWitness_29, t11PairWitness_25, t11PairWitness_64, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_0, t11PairWitness_0, t11PairWitness_26, t11PairWitness_22, t11PairWitness_149, t11PairWitness_22, t11PairWitness_22, t11PairWitness_22, t11PairWitness_25, t11PairWitness_150, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_64, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_0, t11PairWitness_0, t11PairWitness_29, t11PairWitness_153, t11PairWitness_29, t11PairWitness_29, t11PairWitness_29, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_25, t11PairWitness_66, t11PairWitness_64, t11PairWitness_64, t11PairWitness_0, t11PairWitness_0, t11PairWitness_65, t11PairWitness_26, t11PairWitness_26, t11PairWitness_26, t11PairWitness_22, t11PairWitness_22, t11PairWitness_149, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_150, t11PairWitness_150, t11PairWitness_23, t11PairWitness_66, t11PairWitness_64, t11PairWitness_64, t11PairWitness_0, t11PairWitness_0, t11PairWitness_65, t11PairWitness_29, t11PairWitness_29, t11PairWitness_153, t11PairWitness_30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_25_checked :
    ∀ j, T11.IsClique ((t11Cliques 25 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_25 j).Valid (t11Cliques 25) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_26 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_22, t11PairWitness_23, t11PairWitness_0, t11PairWitness_24, t11PairWitness_30, t11PairWitness_73, t11PairWitness_74, t11PairWitness_0, t11PairWitness_75, t11PairWitness_76, t11PairWitness_0, t11PairWitness_26, t11PairWitness_22, t11PairWitness_27, t11PairWitness_22, t11PairWitness_22, t11PairWitness_22, t11PairWitness_30, t11PairWitness_28, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_73, t11PairWitness_74, t11PairWitness_0, t11PairWitness_75, t11PairWitness_76, t11PairWitness_0, t11PairWitness_153, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_30, t11PairWitness_154, t11PairWitness_30, t11PairWitness_30, t11PairWitness_81, t11PairWitness_73, t11PairWitness_73, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_26, t11PairWitness_26, t11PairWitness_26, t11PairWitness_22, t11PairWitness_22, t11PairWitness_27, t11PairWitness_30, t11PairWitness_154, t11PairWitness_30, t11PairWitness_28, t11PairWitness_28, t11PairWitness_23, t11PairWitness_81, t11PairWitness_73, t11PairWitness_73, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_153, t11PairWitness_153, t11PairWitness_24, t11PairWitness_30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_26_checked :
    ∀ j, T11.IsClique ((t11Cliques 26 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_26 j).Valid (t11Cliques 26) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_27 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_22, t11PairWitness_23, t11PairWitness_0, t11PairWitness_24, t11PairWitness_25, t11PairWitness_0, t11PairWitness_83, t11PairWitness_84, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_26, t11PairWitness_22, t11PairWitness_27, t11PairWitness_22, t11PairWitness_22, t11PairWitness_22, t11PairWitness_25, t11PairWitness_28, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_0, t11PairWitness_83, t11PairWitness_84, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_29, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_154, t11PairWitness_25, t11PairWitness_25, t11PairWitness_25, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_91, t11PairWitness_83, t11PairWitness_90, t11PairWitness_26, t11PairWitness_26, t11PairWitness_26, t11PairWitness_22, t11PairWitness_22, t11PairWitness_27, t11PairWitness_154, t11PairWitness_25, t11PairWitness_25, t11PairWitness_28, t11PairWitness_28, t11PairWitness_23, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_91, t11PairWitness_83, t11PairWitness_90, t11PairWitness_29, t11PairWitness_29, t11PairWitness_24, t11PairWitness_154]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_27_checked :
    ∀ j, T11.IsClique ((t11Cliques 27 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_27 j).Valid (t11Cliques 27) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_28 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_155, t11PairWitness_23, t11PairWitness_0, t11PairWitness_24, t11PairWitness_25, t11PairWitness_0, t11PairWitness_0, t11PairWitness_93, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_156, t11PairWitness_155, t11PairWitness_157, t11PairWitness_155, t11PairWitness_155, t11PairWitness_155, t11PairWitness_25, t11PairWitness_28, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_0, t11PairWitness_0, t11PairWitness_93, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_29, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_25, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_0, t11PairWitness_100, t11PairWitness_93, t11PairWitness_156, t11PairWitness_156, t11PairWitness_156, t11PairWitness_155, t11PairWitness_155, t11PairWitness_157, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_28, t11PairWitness_28, t11PairWitness_23, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_0, t11PairWitness_100, t11PairWitness_93, t11PairWitness_29, t11PairWitness_29, t11PairWitness_24, t11PairWitness_30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_28_checked :
    ∀ j, T11.IsClique ((t11Cliques 28 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_28 j).Valid (t11Cliques 28) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_29 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_22, t11PairWitness_158, t11PairWitness_0, t11PairWitness_24, t11PairWitness_25, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_26, t11PairWitness_22, t11PairWitness_27, t11PairWitness_22, t11PairWitness_22, t11PairWitness_22, t11PairWitness_25, t11PairWitness_158, t11PairWitness_158, t11PairWitness_158, t11PairWitness_159, t11PairWitness_158, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_29, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_25, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_111, t11PairWitness_0, t11PairWitness_0, t11PairWitness_26, t11PairWitness_26, t11PairWitness_26, t11PairWitness_22, t11PairWitness_22, t11PairWitness_27, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_159, t11PairWitness_158, t11PairWitness_158, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_111, t11PairWitness_0, t11PairWitness_0, t11PairWitness_29, t11PairWitness_29, t11PairWitness_24, t11PairWitness_30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_29_checked :
    ∀ j, T11.IsClique ((t11Cliques 29 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_29 j).Valid (t11Cliques 29) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_30 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_38, t11PairWitness_39, t11PairWitness_0, t11PairWitness_63, t11PairWitness_160, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_67, t11PairWitness_161, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_162, t11PairWitness_38, t11PairWitness_38, t11PairWitness_163, t11PairWitness_38, t11PairWitness_38, t11PairWitness_160, t11PairWitness_39, t11PairWitness_164, t11PairWitness_39, t11PairWitness_39, t11PairWitness_39, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_0, t11PairWitness_0, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_63, t11PairWitness_160, t11PairWitness_160, t11PairWitness_160, t11PairWitness_0, t11PairWitness_0, t11PairWitness_65, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_72, t11PairWitness_67, t11PairWitness_165, t11PairWitness_166, t11PairWitness_162, t11PairWitness_162, t11PairWitness_38, t11PairWitness_38, t11PairWitness_38, t11PairWitness_160, t11PairWitness_160, t11PairWitness_160, t11PairWitness_39, t11PairWitness_39, t11PairWitness_164, t11PairWitness_0, t11PairWitness_0, t11PairWitness_65, t11PairWitness_71]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_30_checked :
    ∀ j, T11.IsClique ((t11Cliques 30 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_30 j).Valid (t11Cliques 30) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_31 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_31, t11PairWitness_32, t11PairWitness_0, t11PairWitness_33, t11PairWitness_34, t11PairWitness_74, t11PairWitness_0, t11PairWitness_75, t11PairWitness_76, t11PairWitness_0, t11PairWitness_0, t11PairWitness_40, t11PairWitness_36, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_37, t11PairWitness_31, t11PairWitness_163, t11PairWitness_31, t11PairWitness_31, t11PairWitness_31, t11PairWitness_34, t11PairWitness_164, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_74, t11PairWitness_0, t11PairWitness_75, t11PairWitness_76, t11PairWitness_0, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_40, t11PairWitness_167, t11PairWitness_41, t11PairWitness_37, t11PairWitness_37, t11PairWitness_37, t11PairWitness_31, t11PairWitness_31, t11PairWitness_163, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_164, t11PairWitness_164, t11PairWitness_32, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_33]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_31_checked :
    ∀ j, T11.IsClique ((t11Cliques 31 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_31 j).Valid (t11Cliques 31) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_32 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_31, t11PairWitness_32, t11PairWitness_0, t11PairWitness_33, t11PairWitness_34, t11PairWitness_83, t11PairWitness_84, t11PairWitness_0, t11PairWitness_85, t11PairWitness_86, t11PairWitness_0, t11PairWitness_35, t11PairWitness_41, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_37, t11PairWitness_31, t11PairWitness_38, t11PairWitness_31, t11PairWitness_31, t11PairWitness_31, t11PairWitness_34, t11PairWitness_39, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_83, t11PairWitness_84, t11PairWitness_0, t11PairWitness_85, t11PairWitness_86, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_91, t11PairWitness_83, t11PairWitness_86, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_167, t11PairWitness_35, t11PairWitness_41, t11PairWitness_37, t11PairWitness_37, t11PairWitness_37, t11PairWitness_31, t11PairWitness_31, t11PairWitness_38, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_39, t11PairWitness_39, t11PairWitness_32, t11PairWitness_91, t11PairWitness_83, t11PairWitness_86, t11PairWitness_33]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_32_checked :
    ∀ j, T11.IsClique ((t11Cliques 32 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_32 j).Valid (t11Cliques 32) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_33 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_96, t11PairWitness_31, t11PairWitness_32, t11PairWitness_0, t11PairWitness_33, t11PairWitness_34, t11PairWitness_0, t11PairWitness_93, t11PairWitness_94, t11PairWitness_0, t11PairWitness_95, t11PairWitness_96, t11PairWitness_35, t11PairWitness_36, t11PairWitness_96, t11PairWitness_101, t11PairWitness_96, t11PairWitness_37, t11PairWitness_31, t11PairWitness_38, t11PairWitness_31, t11PairWitness_31, t11PairWitness_31, t11PairWitness_34, t11PairWitness_39, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_0, t11PairWitness_93, t11PairWitness_94, t11PairWitness_0, t11PairWitness_95, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_0, t11PairWitness_95, t11PairWitness_93, t11PairWitness_96, t11PairWitness_101, t11PairWitness_96, t11PairWitness_40, t11PairWitness_35, t11PairWitness_168, t11PairWitness_37, t11PairWitness_37, t11PairWitness_37, t11PairWitness_31, t11PairWitness_31, t11PairWitness_38, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_39, t11PairWitness_39, t11PairWitness_32, t11PairWitness_0, t11PairWitness_95, t11PairWitness_93, t11PairWitness_33]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_33_checked :
    ∀ j, T11.IsClique ((t11Cliques 33 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_33 j).Valid (t11Cliques 33) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_34 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_106, t11PairWitness_31, t11PairWitness_32, t11PairWitness_0, t11PairWitness_33, t11PairWitness_34, t11PairWitness_0, t11PairWitness_0, t11PairWitness_104, t11PairWitness_105, t11PairWitness_0, t11PairWitness_106, t11PairWitness_35, t11PairWitness_36, t11PairWitness_106, t11PairWitness_106, t11PairWitness_107, t11PairWitness_37, t11PairWitness_31, t11PairWitness_38, t11PairWitness_31, t11PairWitness_31, t11PairWitness_31, t11PairWitness_34, t11PairWitness_39, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_0, t11PairWitness_0, t11PairWitness_104, t11PairWitness_105, t11PairWitness_0, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_105, t11PairWitness_0, t11PairWitness_0, t11PairWitness_106, t11PairWitness_106, t11PairWitness_107, t11PairWitness_40, t11PairWitness_35, t11PairWitness_41, t11PairWitness_37, t11PairWitness_37, t11PairWitness_37, t11PairWitness_31, t11PairWitness_31, t11PairWitness_38, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_39, t11PairWitness_39, t11PairWitness_32, t11PairWitness_105, t11PairWitness_0, t11PairWitness_0, t11PairWitness_33]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_34_checked :
    ∀ j, T11.IsClique ((t11Cliques 34 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_34 j).Valid (t11Cliques 34) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_35 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_50, t11PairWitness_43, t11PairWitness_0, t11PairWitness_73, t11PairWitness_169, t11PairWitness_0, t11PairWitness_75, t11PairWitness_76, t11PairWitness_0, t11PairWitness_51, t11PairWitness_0, t11PairWitness_77, t11PairWitness_170, t11PairWitness_0, t11PairWitness_79, t11PairWitness_0, t11PairWitness_73, t11PairWitness_169, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_171, t11PairWitness_50, t11PairWitness_50, t11PairWitness_172, t11PairWitness_50, t11PairWitness_50, t11PairWitness_169, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_0, t11PairWitness_75, t11PairWitness_76, t11PairWitness_0, t11PairWitness_81, t11PairWitness_73, t11PairWitness_73, t11PairWitness_169, t11PairWitness_169, t11PairWitness_0, t11PairWitness_170, t11PairWitness_51, t11PairWitness_173, t11PairWitness_0, t11PairWitness_79, t11PairWitness_82, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_81, t11PairWitness_73, t11PairWitness_169, t11PairWitness_174, t11PairWitness_171, t11PairWitness_171, t11PairWitness_50, t11PairWitness_50, t11PairWitness_50, t11PairWitness_169, t11PairWitness_169, t11PairWitness_43, t11PairWitness_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_35_checked :
    ∀ j, T11.IsClique ((t11Cliques 35 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_35 j).Valid (t11Cliques 35) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_36 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_42, t11PairWitness_43, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_84, t11PairWitness_0, t11PairWitness_85, t11PairWitness_86, t11PairWitness_46, t11PairWitness_0, t11PairWitness_47, t11PairWitness_48, t11PairWitness_88, t11PairWitness_0, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_49, t11PairWitness_42, t11PairWitness_172, t11PairWitness_42, t11PairWitness_42, t11PairWitness_42, t11PairWitness_45, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_84, t11PairWitness_0, t11PairWitness_85, t11PairWitness_86, t11PairWitness_44, t11PairWitness_44, t11PairWitness_44, t11PairWitness_45, t11PairWitness_45, t11PairWitness_86, t11PairWitness_48, t11PairWitness_173, t11PairWitness_46, t11PairWitness_88, t11PairWitness_0, t11PairWitness_47, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_44, t11PairWitness_44, t11PairWitness_45, t11PairWitness_49, t11PairWitness_49, t11PairWitness_49, t11PairWitness_42, t11PairWitness_42, t11PairWitness_172, t11PairWitness_45, t11PairWitness_45, t11PairWitness_43, t11PairWitness_86]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_36_checked :
    ∀ j, T11.IsClique ((t11Cliques 36 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_36 j).Valid (t11Cliques 36) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_37 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_92, t11PairWitness_0, t11PairWitness_42, t11PairWitness_43, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_93, t11PairWitness_94, t11PairWitness_0, t11PairWitness_95, t11PairWitness_46, t11PairWitness_92, t11PairWitness_47, t11PairWitness_48, t11PairWitness_97, t11PairWitness_92, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_49, t11PairWitness_42, t11PairWitness_50, t11PairWitness_42, t11PairWitness_42, t11PairWitness_42, t11PairWitness_45, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_93, t11PairWitness_94, t11PairWitness_0, t11PairWitness_95, t11PairWitness_44, t11PairWitness_44, t11PairWitness_44, t11PairWitness_45, t11PairWitness_45, t11PairWitness_93, t11PairWitness_48, t11PairWitness_51, t11PairWitness_46, t11PairWitness_97, t11PairWitness_92, t11PairWitness_47, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_44, t11PairWitness_44, t11PairWitness_45, t11PairWitness_49, t11PairWitness_49, t11PairWitness_49, t11PairWitness_42, t11PairWitness_42, t11PairWitness_50, t11PairWitness_45, t11PairWitness_45, t11PairWitness_43, t11PairWitness_93]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_37_checked :
    ∀ j, T11.IsClique ((t11Cliques 37 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_37 j).Valid (t11Cliques 37) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_38 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_102, t11PairWitness_108, t11PairWitness_42, t11PairWitness_43, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_0, t11PairWitness_104, t11PairWitness_105, t11PairWitness_0, t11PairWitness_46, t11PairWitness_102, t11PairWitness_47, t11PairWitness_48, t11PairWitness_102, t11PairWitness_107, t11PairWitness_108, t11PairWitness_44, t11PairWitness_45, t11PairWitness_108, t11PairWitness_112, t11PairWitness_108, t11PairWitness_49, t11PairWitness_42, t11PairWitness_50, t11PairWitness_42, t11PairWitness_42, t11PairWitness_42, t11PairWitness_45, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_0, t11PairWitness_104, t11PairWitness_105, t11PairWitness_0, t11PairWitness_44, t11PairWitness_44, t11PairWitness_44, t11PairWitness_45, t11PairWitness_45, t11PairWitness_0, t11PairWitness_48, t11PairWitness_51, t11PairWitness_46, t11PairWitness_102, t11PairWitness_107, t11PairWitness_47, t11PairWitness_108, t11PairWitness_112, t11PairWitness_108, t11PairWitness_44, t11PairWitness_44, t11PairWitness_45, t11PairWitness_49, t11PairWitness_49, t11PairWitness_49, t11PairWitness_42, t11PairWitness_42, t11PairWitness_50, t11PairWitness_45, t11PairWitness_45, t11PairWitness_43, t11PairWitness_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_38_checked :
    ∀ j, T11.IsClique ((t11Cliques 38 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_38 j).Valid (t11Cliques 38) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_39 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_52, t11PairWitness_53, t11PairWitness_0, t11PairWitness_83, t11PairWitness_175, t11PairWitness_0, t11PairWitness_85, t11PairWitness_86, t11PairWitness_62, t11PairWitness_57, t11PairWitness_0, t11PairWitness_87, t11PairWitness_176, t11PairWitness_0, t11PairWitness_53, t11PairWitness_0, t11PairWitness_83, t11PairWitness_175, t11PairWitness_0, t11PairWitness_89, t11PairWitness_0, t11PairWitness_83, t11PairWitness_175, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_60, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_175, t11PairWitness_53, t11PairWitness_53, t11PairWitness_53, t11PairWitness_0, t11PairWitness_85, t11PairWitness_86, t11PairWitness_91, t11PairWitness_83, t11PairWitness_175, t11PairWitness_177, t11PairWitness_62, t11PairWitness_62, t11PairWitness_176, t11PairWitness_57, t11PairWitness_0, t11PairWitness_175, t11PairWitness_53, t11PairWitness_53, t11PairWitness_0, t11PairWitness_89, t11PairWitness_91, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_91, t11PairWitness_83, t11PairWitness_175, t11PairWitness_60, t11PairWitness_60, t11PairWitness_52, t11PairWitness_175]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_39_checked :
    ∀ j, T11.IsClique ((t11Cliques 39 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_39 j).Valid (t11Cliques 39) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_40 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_92, t11PairWitness_0, t11PairWitness_0, t11PairWitness_52, t11PairWitness_53, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_94, t11PairWitness_0, t11PairWitness_95, t11PairWitness_56, t11PairWitness_57, t11PairWitness_92, t11PairWitness_58, t11PairWitness_59, t11PairWitness_92, t11PairWitness_53, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_99, t11PairWitness_0, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_60, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_55, t11PairWitness_53, t11PairWitness_53, t11PairWitness_53, t11PairWitness_94, t11PairWitness_0, t11PairWitness_95, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_61, t11PairWitness_56, t11PairWitness_178, t11PairWitness_59, t11PairWitness_57, t11PairWitness_92, t11PairWitness_55, t11PairWitness_53, t11PairWitness_53, t11PairWitness_99, t11PairWitness_0, t11PairWitness_54, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_60, t11PairWitness_60, t11PairWitness_52, t11PairWitness_55]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_40_checked :
    ∀ j, T11.IsClique ((t11Cliques 40 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_40 j).Valid (t11Cliques 40) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_41 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_102, t11PairWitness_103, t11PairWitness_0, t11PairWitness_52, t11PairWitness_53, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_104, t11PairWitness_105, t11PairWitness_0, t11PairWitness_56, t11PairWitness_57, t11PairWitness_102, t11PairWitness_58, t11PairWitness_59, t11PairWitness_107, t11PairWitness_53, t11PairWitness_103, t11PairWitness_54, t11PairWitness_55, t11PairWitness_109, t11PairWitness_103, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_60, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_55, t11PairWitness_53, t11PairWitness_53, t11PairWitness_53, t11PairWitness_104, t11PairWitness_105, t11PairWitness_0, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_61, t11PairWitness_56, t11PairWitness_62, t11PairWitness_59, t11PairWitness_57, t11PairWitness_107, t11PairWitness_55, t11PairWitness_53, t11PairWitness_53, t11PairWitness_109, t11PairWitness_103, t11PairWitness_54, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_60, t11PairWitness_60, t11PairWitness_52, t11PairWitness_55]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_41_checked :
    ∀ j, T11.IsClique ((t11Cliques 41 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_41 j).Valid (t11Cliques 41) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_42 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_92, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_63, t11PairWitness_64, t11PairWitness_0, t11PairWitness_93, t11PairWitness_179, t11PairWitness_0, t11PairWitness_95, t11PairWitness_96, t11PairWitness_67, t11PairWitness_68, t11PairWitness_92, t11PairWitness_97, t11PairWitness_180, t11PairWitness_63, t11PairWitness_64, t11PairWitness_0, t11PairWitness_98, t11PairWitness_179, t11PairWitness_0, t11PairWitness_64, t11PairWitness_0, t11PairWitness_93, t11PairWitness_179, t11PairWitness_0, t11PairWitness_100, t11PairWitness_0, t11PairWitness_93, t11PairWitness_179, t11PairWitness_0, t11PairWitness_95, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_63, t11PairWitness_179, t11PairWitness_64, t11PairWitness_64, t11PairWitness_0, t11PairWitness_95, t11PairWitness_93, t11PairWitness_96, t11PairWitness_101, t11PairWitness_180, t11PairWitness_72, t11PairWitness_67, t11PairWitness_180, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_179, t11PairWitness_64, t11PairWitness_0, t11PairWitness_179, t11PairWitness_64, t11PairWitness_64, t11PairWitness_0, t11PairWitness_100, t11PairWitness_93, t11PairWitness_0, t11PairWitness_95, t11PairWitness_93, t11PairWitness_71]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_42_checked :
    ∀ j, T11.IsClique ((t11Cliques 42 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_42 j).Valid (t11Cliques 42) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_43 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_102, t11PairWitness_103, t11PairWitness_0, t11PairWitness_0, t11PairWitness_63, t11PairWitness_64, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_105, t11PairWitness_0, t11PairWitness_106, t11PairWitness_67, t11PairWitness_68, t11PairWitness_102, t11PairWitness_69, t11PairWitness_70, t11PairWitness_63, t11PairWitness_64, t11PairWitness_103, t11PairWitness_65, t11PairWitness_66, t11PairWitness_103, t11PairWitness_64, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_111, t11PairWitness_0, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_105, t11PairWitness_0, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_63, t11PairWitness_66, t11PairWitness_64, t11PairWitness_64, t11PairWitness_105, t11PairWitness_0, t11PairWitness_65, t11PairWitness_106, t11PairWitness_69, t11PairWitness_70, t11PairWitness_72, t11PairWitness_67, t11PairWitness_70, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_66, t11PairWitness_64, t11PairWitness_103, t11PairWitness_66, t11PairWitness_64, t11PairWitness_64, t11PairWitness_111, t11PairWitness_0, t11PairWitness_65, t11PairWitness_105, t11PairWitness_0, t11PairWitness_65, t11PairWitness_71]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_43_checked :
    ∀ j, T11.IsClique ((t11Cliques 43 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_43 j).Valid (t11Cliques 43) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_44 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_102, t11PairWitness_103, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_73, t11PairWitness_74, t11PairWitness_0, t11PairWitness_104, t11PairWitness_76, t11PairWitness_0, t11PairWitness_106, t11PairWitness_102, t11PairWitness_77, t11PairWitness_78, t11PairWitness_102, t11PairWitness_107, t11PairWitness_108, t11PairWitness_73, t11PairWitness_74, t11PairWitness_103, t11PairWitness_109, t11PairWitness_80, t11PairWitness_73, t11PairWitness_74, t11PairWitness_0, t11PairWitness_110, t11PairWitness_76, t11PairWitness_0, t11PairWitness_74, t11PairWitness_0, t11PairWitness_104, t11PairWitness_76, t11PairWitness_0, t11PairWitness_0, t11PairWitness_104, t11PairWitness_76, t11PairWitness_0, t11PairWitness_81, t11PairWitness_73, t11PairWitness_73, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_78, t11PairWitness_106, t11PairWitness_107, t11PairWitness_102, t11PairWitness_107, t11PairWitness_82, t11PairWitness_108, t11PairWitness_112, t11PairWitness_80, t11PairWitness_81, t11PairWitness_73, t11PairWitness_80, t11PairWitness_81, t11PairWitness_73, t11PairWitness_73, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_44_checked :
    ∀ j, T11.IsClique ((t11Cliques 44 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_44 j).Valid (t11Cliques 44) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_45 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_116, t11PairWitness_114, t11PairWitness_0, t11PairWitness_67, t11PairWitness_161, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_8, t11PairWitness_9, t11PairWitness_0, t11PairWitness_67, t11PairWitness_161, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_181, t11PairWitness_116, t11PairWitness_116, t11PairWitness_182, t11PairWitness_116, t11PairWitness_117, t11PairWitness_183, t11PairWitness_114, t11PairWitness_114, t11PairWitness_114, t11PairWitness_119, t11PairWitness_114, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_8, t11PairWitness_9, t11PairWitness_72, t11PairWitness_67, t11PairWitness_120, t11PairWitness_121, t11PairWitness_165, t11PairWitness_8, t11PairWitness_9, t11PairWitness_8, t11PairWitness_9, t11PairWitness_9, t11PairWitness_0, t11PairWitness_69, t11PairWitness_70, t11PairWitness_72, t11PairWitness_67, t11PairWitness_165, t11PairWitness_184, t11PairWitness_181, t11PairWitness_122, t11PairWitness_116, t11PairWitness_117, t11PairWitness_117, t11PairWitness_183, t11PairWitness_185, t11PairWitness_183, t11PairWitness_119, t11PairWitness_114, t11PairWitness_114, t11PairWitness_8, t11PairWitness_9, t11PairWitness_9, t11PairWitness_121]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_45_checked :
    ∀ j, T11.IsClique ((t11Cliques 45 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_45 j).Valid (t11Cliques 45) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_46 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_113, t11PairWitness_114, t11PairWitness_0, t11PairWitness_40, t11PairWitness_36, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_129, t11PairWitness_9, t11PairWitness_0, t11PairWitness_40, t11PairWitness_36, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_115, t11PairWitness_113, t11PairWitness_182, t11PairWitness_113, t11PairWitness_113, t11PairWitness_186, t11PairWitness_118, t11PairWitness_114, t11PairWitness_114, t11PairWitness_114, t11PairWitness_119, t11PairWitness_114, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_129, t11PairWitness_9, t11PairWitness_40, t11PairWitness_167, t11PairWitness_187, t11PairWitness_121, t11PairWitness_41, t11PairWitness_129, t11PairWitness_9, t11PairWitness_129, t11PairWitness_9, t11PairWitness_9, t11PairWitness_78, t11PairWitness_0, t11PairWitness_79, t11PairWitness_40, t11PairWitness_167, t11PairWitness_41, t11PairWitness_115, t11PairWitness_115, t11PairWitness_188, t11PairWitness_113, t11PairWitness_186, t11PairWitness_186, t11PairWitness_118, t11PairWitness_123, t11PairWitness_118, t11PairWitness_119, t11PairWitness_114, t11PairWitness_114, t11PairWitness_129, t11PairWitness_9, t11PairWitness_9, t11PairWitness_121]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_46_checked :
    ∀ j, T11.IsClique ((t11Cliques 46 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_46 j).Valid (t11Cliques 46) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_47 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_113, t11PairWitness_114, t11PairWitness_0, t11PairWitness_35, t11PairWitness_41, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_8, t11PairWitness_130, t11PairWitness_0, t11PairWitness_35, t11PairWitness_41, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_115, t11PairWitness_113, t11PairWitness_116, t11PairWitness_113, t11PairWitness_113, t11PairWitness_117, t11PairWitness_118, t11PairWitness_114, t11PairWitness_114, t11PairWitness_114, t11PairWitness_119, t11PairWitness_114, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_8, t11PairWitness_130, t11PairWitness_167, t11PairWitness_35, t11PairWitness_120, t11PairWitness_35, t11PairWitness_41, t11PairWitness_8, t11PairWitness_41, t11PairWitness_8, t11PairWitness_87, t11PairWitness_130, t11PairWitness_87, t11PairWitness_88, t11PairWitness_0, t11PairWitness_167, t11PairWitness_35, t11PairWitness_41, t11PairWitness_115, t11PairWitness_115, t11PairWitness_122, t11PairWitness_113, t11PairWitness_117, t11PairWitness_117, t11PairWitness_118, t11PairWitness_123, t11PairWitness_118, t11PairWitness_119, t11PairWitness_114, t11PairWitness_114, t11PairWitness_8, t11PairWitness_87, t11PairWitness_130, t11PairWitness_167]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_47_checked :
    ∀ j, T11.IsClique ((t11Cliques 47 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_47 j).Valid (t11Cliques 47) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_48 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_4, t11PairWitness_1, t11PairWitness_51, t11PairWitness_0, t11PairWitness_77, t11PairWitness_170, t11PairWitness_0, t11PairWitness_79, t11PairWitness_127, t11PairWitness_3, t11PairWitness_51, t11PairWitness_0, t11PairWitness_77, t11PairWitness_170, t11PairWitness_0, t11PairWitness_79, t11PairWitness_4, t11PairWitness_124, t11PairWitness_4, t11PairWitness_4, t11PairWitness_4, t11PairWitness_128, t11PairWitness_6, t11PairWitness_1, t11PairWitness_1, t11PairWitness_1, t11PairWitness_7, t11PairWitness_1, t11PairWitness_170, t11PairWitness_51, t11PairWitness_173, t11PairWitness_187, t11PairWitness_121, t11PairWitness_0, t11PairWitness_79, t11PairWitness_127, t11PairWitness_3, t11PairWitness_82, t11PairWitness_127, t11PairWitness_3, t11PairWitness_127, t11PairWitness_3, t11PairWitness_3, t11PairWitness_170, t11PairWitness_51, t11PairWitness_173, t11PairWitness_0, t11PairWitness_79, t11PairWitness_82, t11PairWitness_4, t11PairWitness_4, t11PairWitness_128, t11PairWitness_124, t11PairWitness_128, t11PairWitness_128, t11PairWitness_6, t11PairWitness_10, t11PairWitness_6, t11PairWitness_7, t11PairWitness_1, t11PairWitness_1, t11PairWitness_187, t11PairWitness_121, t11PairWitness_121, t11PairWitness_3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_48_checked :
    ∀ j, T11.IsClique ((t11Cliques 48 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_48 j).Valid (t11Cliques 48) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_49 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_4, t11PairWitness_1, t11PairWitness_46, t11PairWitness_0, t11PairWitness_47, t11PairWitness_48, t11PairWitness_88, t11PairWitness_0, t11PairWitness_2, t11PairWitness_130, t11PairWitness_46, t11PairWitness_0, t11PairWitness_47, t11PairWitness_48, t11PairWitness_88, t11PairWitness_0, t11PairWitness_4, t11PairWitness_124, t11PairWitness_4, t11PairWitness_4, t11PairWitness_4, t11PairWitness_5, t11PairWitness_6, t11PairWitness_1, t11PairWitness_1, t11PairWitness_1, t11PairWitness_7, t11PairWitness_1, t11PairWitness_48, t11PairWitness_173, t11PairWitness_46, t11PairWitness_120, t11PairWitness_46, t11PairWitness_88, t11PairWitness_0, t11PairWitness_2, t11PairWitness_130, t11PairWitness_47, t11PairWitness_2, t11PairWitness_47, t11PairWitness_2, t11PairWitness_48, t11PairWitness_130, t11PairWitness_48, t11PairWitness_173, t11PairWitness_46, t11PairWitness_88, t11PairWitness_0, t11PairWitness_47, t11PairWitness_4, t11PairWitness_4, t11PairWitness_5, t11PairWitness_124, t11PairWitness_5, t11PairWitness_5, t11PairWitness_6, t11PairWitness_10, t11PairWitness_6, t11PairWitness_7, t11PairWitness_1, t11PairWitness_1, t11PairWitness_120, t11PairWitness_48, t11PairWitness_173, t11PairWitness_130]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_49_checked :
    ∀ j, T11.IsClique ((t11Cliques 49 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_49 j).Valid (t11Cliques 49) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_50 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_6, t11PairWitness_62, t11PairWitness_57, t11PairWitness_0, t11PairWitness_87, t11PairWitness_176, t11PairWitness_0, t11PairWitness_2, t11PairWitness_130, t11PairWitness_62, t11PairWitness_57, t11PairWitness_0, t11PairWitness_87, t11PairWitness_176, t11PairWitness_0, t11PairWitness_124, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_0, t11PairWitness_5, t11PairWitness_6, t11PairWitness_125, t11PairWitness_6, t11PairWitness_6, t11PairWitness_10, t11PairWitness_6, t11PairWitness_177, t11PairWitness_62, t11PairWitness_62, t11PairWitness_8, t11PairWitness_62, t11PairWitness_176, t11PairWitness_57, t11PairWitness_2, t11PairWitness_57, t11PairWitness_0, t11PairWitness_2, t11PairWitness_130, t11PairWitness_2, t11PairWitness_87, t11PairWitness_176, t11PairWitness_177, t11PairWitness_62, t11PairWitness_62, t11PairWitness_176, t11PairWitness_57, t11PairWitness_0, t11PairWitness_124, t11PairWitness_124, t11PairWitness_5, t11PairWitness_0, t11PairWitness_5, t11PairWitness_5, t11PairWitness_6, t11PairWitness_10, t11PairWitness_6, t11PairWitness_126, t11PairWitness_125, t11PairWitness_6, t11PairWitness_8, t11PairWitness_177, t11PairWitness_62, t11PairWitness_176]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_50_checked :
    ∀ j, T11.IsClique ((t11Cliques 50 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_50 j).Valid (t11Cliques 50) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_51 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_16, t11PairWitness_0, t11PairWitness_50, t11PairWitness_131, t11PairWitness_0, t11PairWitness_73, t11PairWitness_169, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_20, t11PairWitness_132, t11PairWitness_16, t11PairWitness_133, t11PairWitness_16, t11PairWitness_16, t11PairWitness_16, t11PairWitness_0, t11PairWitness_73, t11PairWitness_169, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_171, t11PairWitness_50, t11PairWitness_50, t11PairWitness_172, t11PairWitness_50, t11PairWitness_134, t11PairWitness_189, t11PairWitness_131, t11PairWitness_131, t11PairWitness_131, t11PairWitness_131, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_20, t11PairWitness_81, t11PairWitness_73, t11PairWitness_136, t11PairWitness_169, t11PairWitness_20, t11PairWitness_20, t11PairWitness_190, t11PairWitness_132, t11PairWitness_132, t11PairWitness_16, t11PairWitness_16, t11PairWitness_133, t11PairWitness_0, t11PairWitness_75, t11PairWitness_80, t11PairWitness_81, t11PairWitness_73, t11PairWitness_169, t11PairWitness_174, t11PairWitness_171, t11PairWitness_138, t11PairWitness_50, t11PairWitness_134, t11PairWitness_134, t11PairWitness_189, t11PairWitness_189, t11PairWitness_131, t11PairWitness_20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_51_checked :
    ∀ j, T11.IsClique ((t11Cliques 51 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_51 j).Valid (t11Cliques 51) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_52 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_16, t11PairWitness_0, t11PairWitness_42, t11PairWitness_131, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_144, t11PairWitness_132, t11PairWitness_16, t11PairWitness_133, t11PairWitness_16, t11PairWitness_16, t11PairWitness_16, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_49, t11PairWitness_42, t11PairWitness_172, t11PairWitness_42, t11PairWitness_42, t11PairWitness_191, t11PairWitness_135, t11PairWitness_131, t11PairWitness_131, t11PairWitness_131, t11PairWitness_131, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_144, t11PairWitness_44, t11PairWitness_44, t11PairWitness_192, t11PairWitness_45, t11PairWitness_144, t11PairWitness_144, t11PairWitness_137, t11PairWitness_132, t11PairWitness_132, t11PairWitness_16, t11PairWitness_16, t11PairWitness_133, t11PairWitness_84, t11PairWitness_0, t11PairWitness_89, t11PairWitness_44, t11PairWitness_44, t11PairWitness_45, t11PairWitness_49, t11PairWitness_49, t11PairWitness_193, t11PairWitness_42, t11PairWitness_191, t11PairWitness_191, t11PairWitness_135, t11PairWitness_135, t11PairWitness_131, t11PairWitness_144]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_52_checked :
    ∀ j, T11.IsClique ((t11Cliques 52 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_52 j).Valid (t11Cliques 52) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_53 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_145, t11PairWitness_0, t11PairWitness_42, t11PairWitness_131, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_20, t11PairWitness_132, t11PairWitness_145, t11PairWitness_194, t11PairWitness_195, t11PairWitness_146, t11PairWitness_145, t11PairWitness_0, t11PairWitness_44, t11PairWitness_45, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_49, t11PairWitness_42, t11PairWitness_50, t11PairWitness_42, t11PairWitness_42, t11PairWitness_134, t11PairWitness_135, t11PairWitness_131, t11PairWitness_131, t11PairWitness_131, t11PairWitness_131, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_20, t11PairWitness_44, t11PairWitness_44, t11PairWitness_136, t11PairWitness_45, t11PairWitness_20, t11PairWitness_20, t11PairWitness_137, t11PairWitness_132, t11PairWitness_132, t11PairWitness_146, t11PairWitness_145, t11PairWitness_196, t11PairWitness_98, t11PairWitness_99, t11PairWitness_0, t11PairWitness_44, t11PairWitness_44, t11PairWitness_45, t11PairWitness_49, t11PairWitness_49, t11PairWitness_138, t11PairWitness_42, t11PairWitness_134, t11PairWitness_134, t11PairWitness_135, t11PairWitness_135, t11PairWitness_131, t11PairWitness_20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_53_checked :
    ∀ j, T11.IsClique ((t11Cliques 53 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_53 j).Valid (t11Cliques 53) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_54 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_11, t11PairWitness_0, t11PairWitness_17, t11PairWitness_13, t11PairWitness_53, t11PairWitness_0, t11PairWitness_83, t11PairWitness_175, t11PairWitness_0, t11PairWitness_89, t11PairWitness_142, t11PairWitness_15, t11PairWitness_133, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_11, t11PairWitness_53, t11PairWitness_0, t11PairWitness_83, t11PairWitness_175, t11PairWitness_0, t11PairWitness_89, t11PairWitness_17, t11PairWitness_139, t11PairWitness_17, t11PairWitness_17, t11PairWitness_17, t11PairWitness_143, t11PairWitness_19, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_175, t11PairWitness_53, t11PairWitness_53, t11PairWitness_192, t11PairWitness_0, t11PairWitness_89, t11PairWitness_142, t11PairWitness_91, t11PairWitness_142, t11PairWitness_142, t11PairWitness_21, t11PairWitness_15, t11PairWitness_15, t11PairWitness_133, t11PairWitness_133, t11PairWitness_11, t11PairWitness_175, t11PairWitness_53, t11PairWitness_53, t11PairWitness_0, t11PairWitness_89, t11PairWitness_91, t11PairWitness_17, t11PairWitness_17, t11PairWitness_143, t11PairWitness_139, t11PairWitness_143, t11PairWitness_143, t11PairWitness_19, t11PairWitness_19, t11PairWitness_13, t11PairWitness_192]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_54_checked :
    ∀ j, T11.IsClique ((t11Cliques 54 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_54 j).Valid (t11Cliques 54) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_55 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_145, t11PairWitness_0, t11PairWitness_17, t11PairWitness_13, t11PairWitness_53, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_99, t11PairWitness_0, t11PairWitness_14, t11PairWitness_15, t11PairWitness_197, t11PairWitness_145, t11PairWitness_198, t11PairWitness_199, t11PairWitness_145, t11PairWitness_53, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_99, t11PairWitness_0, t11PairWitness_17, t11PairWitness_139, t11PairWitness_17, t11PairWitness_17, t11PairWitness_17, t11PairWitness_18, t11PairWitness_19, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_13, t11PairWitness_55, t11PairWitness_53, t11PairWitness_53, t11PairWitness_136, t11PairWitness_99, t11PairWitness_0, t11PairWitness_14, t11PairWitness_54, t11PairWitness_14, t11PairWitness_14, t11PairWitness_21, t11PairWitness_15, t11PairWitness_15, t11PairWitness_199, t11PairWitness_200, t11PairWitness_145, t11PairWitness_55, t11PairWitness_53, t11PairWitness_53, t11PairWitness_99, t11PairWitness_0, t11PairWitness_54, t11PairWitness_17, t11PairWitness_17, t11PairWitness_18, t11PairWitness_139, t11PairWitness_18, t11PairWitness_18, t11PairWitness_19, t11PairWitness_19, t11PairWitness_13, t11PairWitness_136]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_55_checked :
    ∀ j, T11.IsClique ((t11Cliques 55 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_55 j).Valid (t11Cliques 55) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_56 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_145, t11PairWitness_0, t11PairWitness_12, t11PairWitness_19, t11PairWitness_63, t11PairWitness_64, t11PairWitness_0, t11PairWitness_98, t11PairWitness_179, t11PairWitness_0, t11PairWitness_14, t11PairWitness_21, t11PairWitness_201, t11PairWitness_202, t11PairWitness_145, t11PairWitness_146, t11PairWitness_203, t11PairWitness_63, t11PairWitness_64, t11PairWitness_0, t11PairWitness_98, t11PairWitness_179, t11PairWitness_0, t11PairWitness_139, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_12, t11PairWitness_18, t11PairWitness_19, t11PairWitness_140, t11PairWitness_19, t11PairWitness_19, t11PairWitness_19, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_20, t11PairWitness_179, t11PairWitness_64, t11PairWitness_14, t11PairWitness_0, t11PairWitness_14, t11PairWitness_14, t11PairWitness_21, t11PairWitness_141, t11PairWitness_21, t11PairWitness_204, t11PairWitness_201, t11PairWitness_203, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_179, t11PairWitness_64, t11PairWitness_0, t11PairWitness_139, t11PairWitness_139, t11PairWitness_18, t11PairWitness_12, t11PairWitness_18, t11PairWitness_18, t11PairWitness_19, t11PairWitness_19, t11PairWitness_140, t11PairWitness_20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_56_checked :
    ∀ j, T11.IsClique ((t11Cliques 56 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_56 j).Valid (t11Cliques 56) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_57 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_27, t11PairWitness_28, t11PairWitness_0, t11PairWitness_52, t11PairWitness_147, t11PairWitness_0, t11PairWitness_83, t11PairWitness_175, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_148, t11PairWitness_27, t11PairWitness_27, t11PairWitness_149, t11PairWitness_27, t11PairWitness_27, t11PairWitness_147, t11PairWitness_28, t11PairWitness_150, t11PairWitness_28, t11PairWitness_28, t11PairWitness_28, t11PairWitness_0, t11PairWitness_83, t11PairWitness_175, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_60, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_205, t11PairWitness_147, t11PairWitness_147, t11PairWitness_147, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_91, t11PairWitness_83, t11PairWitness_175, t11PairWitness_152, t11PairWitness_148, t11PairWitness_148, t11PairWitness_27, t11PairWitness_27, t11PairWitness_27, t11PairWitness_205, t11PairWitness_147, t11PairWitness_147, t11PairWitness_28, t11PairWitness_28, t11PairWitness_150, t11PairWitness_0, t11PairWitness_85, t11PairWitness_90, t11PairWitness_91, t11PairWitness_83, t11PairWitness_175, t11PairWitness_60, t11PairWitness_60, t11PairWitness_52, t11PairWitness_205]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_57_checked :
    ∀ j, T11.IsClique ((t11Cliques 57 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_57 j).Valid (t11Cliques 57) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_58 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_157, t11PairWitness_28, t11PairWitness_0, t11PairWitness_52, t11PairWitness_147, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_206, t11PairWitness_157, t11PairWitness_157, t11PairWitness_207, t11PairWitness_157, t11PairWitness_157, t11PairWitness_147, t11PairWitness_28, t11PairWitness_150, t11PairWitness_28, t11PairWitness_28, t11PairWitness_28, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_60, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_151, t11PairWitness_147, t11PairWitness_147, t11PairWitness_147, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_208, t11PairWitness_206, t11PairWitness_206, t11PairWitness_157, t11PairWitness_157, t11PairWitness_157, t11PairWitness_151, t11PairWitness_147, t11PairWitness_147, t11PairWitness_28, t11PairWitness_28, t11PairWitness_150, t11PairWitness_94, t11PairWitness_0, t11PairWitness_100, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_60, t11PairWitness_60, t11PairWitness_52, t11PairWitness_151]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_58_checked :
    ∀ j, T11.IsClique ((t11Cliques 58 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_58 j).Valid (t11Cliques 58) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_59 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_27, t11PairWitness_158, t11PairWitness_0, t11PairWitness_52, t11PairWitness_147, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_148, t11PairWitness_27, t11PairWitness_27, t11PairWitness_149, t11PairWitness_27, t11PairWitness_27, t11PairWitness_147, t11PairWitness_158, t11PairWitness_54, t11PairWitness_55, t11PairWitness_159, t11PairWitness_158, t11PairWitness_0, t11PairWitness_54, t11PairWitness_55, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_60, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_52, t11PairWitness_151, t11PairWitness_147, t11PairWitness_147, t11PairWitness_147, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_152, t11PairWitness_148, t11PairWitness_148, t11PairWitness_27, t11PairWitness_27, t11PairWitness_27, t11PairWitness_151, t11PairWitness_147, t11PairWitness_147, t11PairWitness_159, t11PairWitness_158, t11PairWitness_54, t11PairWitness_110, t11PairWitness_111, t11PairWitness_0, t11PairWitness_54, t11PairWitness_54, t11PairWitness_55, t11PairWitness_60, t11PairWitness_60, t11PairWitness_52, t11PairWitness_151]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_59_checked :
    ∀ j, T11.IsClique ((t11Cliques 59 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_59 j).Valid (t11Cliques 59) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_60 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_155, t11PairWitness_23, t11PairWitness_0, t11PairWitness_29, t11PairWitness_25, t11PairWitness_64, t11PairWitness_0, t11PairWitness_93, t11PairWitness_179, t11PairWitness_0, t11PairWitness_100, t11PairWitness_156, t11PairWitness_155, t11PairWitness_207, t11PairWitness_155, t11PairWitness_155, t11PairWitness_155, t11PairWitness_25, t11PairWitness_150, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_23, t11PairWitness_64, t11PairWitness_0, t11PairWitness_93, t11PairWitness_179, t11PairWitness_0, t11PairWitness_100, t11PairWitness_29, t11PairWitness_153, t11PairWitness_29, t11PairWitness_29, t11PairWitness_29, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_25, t11PairWitness_179, t11PairWitness_64, t11PairWitness_64, t11PairWitness_0, t11PairWitness_100, t11PairWitness_93, t11PairWitness_156, t11PairWitness_156, t11PairWitness_156, t11PairWitness_155, t11PairWitness_155, t11PairWitness_207, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_150, t11PairWitness_150, t11PairWitness_23, t11PairWitness_179, t11PairWitness_64, t11PairWitness_64, t11PairWitness_0, t11PairWitness_100, t11PairWitness_93, t11PairWitness_29, t11PairWitness_29, t11PairWitness_153, t11PairWitness_30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_60_checked :
    ∀ j, T11.IsClique ((t11Cliques 60 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_60 j).Valid (t11Cliques 60) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_61 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_22, t11PairWitness_158, t11PairWitness_0, t11PairWitness_29, t11PairWitness_25, t11PairWitness_64, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_111, t11PairWitness_0, t11PairWitness_26, t11PairWitness_22, t11PairWitness_149, t11PairWitness_22, t11PairWitness_22, t11PairWitness_22, t11PairWitness_25, t11PairWitness_64, t11PairWitness_158, t11PairWitness_65, t11PairWitness_66, t11PairWitness_158, t11PairWitness_64, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_111, t11PairWitness_0, t11PairWitness_29, t11PairWitness_153, t11PairWitness_29, t11PairWitness_29, t11PairWitness_29, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_25, t11PairWitness_66, t11PairWitness_64, t11PairWitness_64, t11PairWitness_111, t11PairWitness_0, t11PairWitness_65, t11PairWitness_26, t11PairWitness_26, t11PairWitness_26, t11PairWitness_22, t11PairWitness_22, t11PairWitness_149, t11PairWitness_30, t11PairWitness_25, t11PairWitness_25, t11PairWitness_66, t11PairWitness_64, t11PairWitness_158, t11PairWitness_66, t11PairWitness_64, t11PairWitness_64, t11PairWitness_111, t11PairWitness_0, t11PairWitness_65, t11PairWitness_29, t11PairWitness_29, t11PairWitness_153, t11PairWitness_30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_61_checked :
    ∀ j, T11.IsClique ((t11Cliques 61 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_61 j).Valid (t11Cliques 61) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_62 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_22, t11PairWitness_158, t11PairWitness_0, t11PairWitness_24, t11PairWitness_30, t11PairWitness_73, t11PairWitness_74, t11PairWitness_0, t11PairWitness_110, t11PairWitness_76, t11PairWitness_0, t11PairWitness_26, t11PairWitness_22, t11PairWitness_27, t11PairWitness_22, t11PairWitness_22, t11PairWitness_22, t11PairWitness_30, t11PairWitness_73, t11PairWitness_74, t11PairWitness_158, t11PairWitness_159, t11PairWitness_209, t11PairWitness_73, t11PairWitness_74, t11PairWitness_0, t11PairWitness_110, t11PairWitness_76, t11PairWitness_0, t11PairWitness_153, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_24, t11PairWitness_30, t11PairWitness_154, t11PairWitness_30, t11PairWitness_30, t11PairWitness_81, t11PairWitness_73, t11PairWitness_73, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_26, t11PairWitness_26, t11PairWitness_26, t11PairWitness_22, t11PairWitness_22, t11PairWitness_27, t11PairWitness_30, t11PairWitness_154, t11PairWitness_30, t11PairWitness_81, t11PairWitness_73, t11PairWitness_209, t11PairWitness_81, t11PairWitness_73, t11PairWitness_73, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_153, t11PairWitness_153, t11PairWitness_24, t11PairWitness_30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_62_checked :
    ∀ j, T11.IsClique ((t11Cliques 62 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_62 j).Valid (t11Cliques 62) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_63 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_96, t11PairWitness_38, t11PairWitness_39, t11PairWitness_0, t11PairWitness_63, t11PairWitness_160, t11PairWitness_0, t11PairWitness_93, t11PairWitness_179, t11PairWitness_0, t11PairWitness_95, t11PairWitness_96, t11PairWitness_67, t11PairWitness_161, t11PairWitness_96, t11PairWitness_101, t11PairWitness_180, t11PairWitness_162, t11PairWitness_38, t11PairWitness_38, t11PairWitness_163, t11PairWitness_38, t11PairWitness_38, t11PairWitness_160, t11PairWitness_39, t11PairWitness_164, t11PairWitness_39, t11PairWitness_39, t11PairWitness_39, t11PairWitness_0, t11PairWitness_93, t11PairWitness_179, t11PairWitness_0, t11PairWitness_95, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_63, t11PairWitness_160, t11PairWitness_160, t11PairWitness_160, t11PairWitness_0, t11PairWitness_95, t11PairWitness_93, t11PairWitness_96, t11PairWitness_101, t11PairWitness_180, t11PairWitness_72, t11PairWitness_67, t11PairWitness_210, t11PairWitness_166, t11PairWitness_162, t11PairWitness_162, t11PairWitness_38, t11PairWitness_38, t11PairWitness_38, t11PairWitness_160, t11PairWitness_160, t11PairWitness_160, t11PairWitness_39, t11PairWitness_39, t11PairWitness_164, t11PairWitness_0, t11PairWitness_95, t11PairWitness_93, t11PairWitness_71]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_63_checked :
    ∀ j, T11.IsClique ((t11Cliques 63 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_63 j).Valid (t11Cliques 63) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_64 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_106, t11PairWitness_38, t11PairWitness_39, t11PairWitness_0, t11PairWitness_63, t11PairWitness_160, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_105, t11PairWitness_0, t11PairWitness_106, t11PairWitness_67, t11PairWitness_161, t11PairWitness_106, t11PairWitness_69, t11PairWitness_70, t11PairWitness_162, t11PairWitness_38, t11PairWitness_38, t11PairWitness_163, t11PairWitness_38, t11PairWitness_38, t11PairWitness_160, t11PairWitness_39, t11PairWitness_164, t11PairWitness_39, t11PairWitness_39, t11PairWitness_39, t11PairWitness_0, t11PairWitness_65, t11PairWitness_66, t11PairWitness_105, t11PairWitness_0, t11PairWitness_71, t11PairWitness_63, t11PairWitness_63, t11PairWitness_63, t11PairWitness_160, t11PairWitness_160, t11PairWitness_160, t11PairWitness_105, t11PairWitness_0, t11PairWitness_65, t11PairWitness_106, t11PairWitness_69, t11PairWitness_70, t11PairWitness_72, t11PairWitness_67, t11PairWitness_165, t11PairWitness_166, t11PairWitness_162, t11PairWitness_162, t11PairWitness_38, t11PairWitness_38, t11PairWitness_38, t11PairWitness_160, t11PairWitness_160, t11PairWitness_160, t11PairWitness_39, t11PairWitness_39, t11PairWitness_164, t11PairWitness_105, t11PairWitness_0, t11PairWitness_65, t11PairWitness_71]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_64_checked :
    ∀ j, T11.IsClique ((t11Cliques 64 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_64 j).Valid (t11Cliques 64) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_65 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_106, t11PairWitness_31, t11PairWitness_32, t11PairWitness_0, t11PairWitness_33, t11PairWitness_34, t11PairWitness_74, t11PairWitness_0, t11PairWitness_104, t11PairWitness_76, t11PairWitness_0, t11PairWitness_106, t11PairWitness_40, t11PairWitness_36, t11PairWitness_78, t11PairWitness_106, t11PairWitness_107, t11PairWitness_37, t11PairWitness_31, t11PairWitness_163, t11PairWitness_31, t11PairWitness_31, t11PairWitness_31, t11PairWitness_34, t11PairWitness_164, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_32, t11PairWitness_74, t11PairWitness_0, t11PairWitness_104, t11PairWitness_76, t11PairWitness_0, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_33, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_78, t11PairWitness_106, t11PairWitness_107, t11PairWitness_40, t11PairWitness_167, t11PairWitness_41, t11PairWitness_37, t11PairWitness_37, t11PairWitness_37, t11PairWitness_31, t11PairWitness_31, t11PairWitness_163, t11PairWitness_34, t11PairWitness_34, t11PairWitness_34, t11PairWitness_164, t11PairWitness_164, t11PairWitness_32, t11PairWitness_76, t11PairWitness_74, t11PairWitness_0, t11PairWitness_33]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_65_checked :
    ∀ j, T11.IsClique ((t11Cliques 65 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_65 j).Valid (t11Cliques 65) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private def t11PairRow_66 : Fin 67 → T11CliquePairWitness :=
  ![t11PairWitness_0, t11PairWitness_102, t11PairWitness_108, t11PairWitness_50, t11PairWitness_43, t11PairWitness_0, t11PairWitness_73, t11PairWitness_169, t11PairWitness_0, t11PairWitness_104, t11PairWitness_76, t11PairWitness_0, t11PairWitness_51, t11PairWitness_102, t11PairWitness_77, t11PairWitness_170, t11PairWitness_102, t11PairWitness_107, t11PairWitness_108, t11PairWitness_73, t11PairWitness_169, t11PairWitness_108, t11PairWitness_112, t11PairWitness_80, t11PairWitness_171, t11PairWitness_50, t11PairWitness_50, t11PairWitness_172, t11PairWitness_50, t11PairWitness_50, t11PairWitness_169, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_43, t11PairWitness_0, t11PairWitness_104, t11PairWitness_76, t11PairWitness_0, t11PairWitness_81, t11PairWitness_73, t11PairWitness_73, t11PairWitness_169, t11PairWitness_169, t11PairWitness_0, t11PairWitness_170, t11PairWitness_51, t11PairWitness_173, t11PairWitness_102, t11PairWitness_107, t11PairWitness_82, t11PairWitness_108, t11PairWitness_112, t11PairWitness_80, t11PairWitness_81, t11PairWitness_73, t11PairWitness_169, t11PairWitness_174, t11PairWitness_171, t11PairWitness_171, t11PairWitness_50, t11PairWitness_50, t11PairWitness_50, t11PairWitness_169, t11PairWitness_169, t11PairWitness_43, t11PairWitness_0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem t11PairRow_66_checked :
    ∀ j, T11.IsClique ((t11Cliques 66 ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) ∨
      (t11PairRow_66 j).Valid (t11Cliques 66) (t11Cliques j) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem t11PairWitness_exists :
    ∀ i j, ¬T11.IsClique ((t11Cliques i ∪ t11Cliques j : Finset (Fin 11)) : Set (Fin 11)) →
      ∃ w : T11CliquePairWitness, w.Valid (t11Cliques i) (t11Cliques j) := by
  intro i
  fin_cases i
  · intro j hn
    exact ⟨t11PairRow_0 j, (t11PairRow_0_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_1 j, (t11PairRow_1_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_2 j, (t11PairRow_2_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_3 j, (t11PairRow_3_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_4 j, (t11PairRow_4_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_5 j, (t11PairRow_5_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_6 j, (t11PairRow_6_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_7 j, (t11PairRow_7_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_8 j, (t11PairRow_8_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_9 j, (t11PairRow_9_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_10 j, (t11PairRow_10_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_11 j, (t11PairRow_11_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_12 j, (t11PairRow_12_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_13 j, (t11PairRow_13_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_14 j, (t11PairRow_14_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_15 j, (t11PairRow_15_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_16 j, (t11PairRow_16_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_17 j, (t11PairRow_17_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_18 j, (t11PairRow_18_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_19 j, (t11PairRow_19_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_20 j, (t11PairRow_20_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_21 j, (t11PairRow_21_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_22 j, (t11PairRow_22_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_23 j, (t11PairRow_23_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_24 j, (t11PairRow_24_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_25 j, (t11PairRow_25_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_26 j, (t11PairRow_26_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_27 j, (t11PairRow_27_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_28 j, (t11PairRow_28_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_29 j, (t11PairRow_29_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_30 j, (t11PairRow_30_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_31 j, (t11PairRow_31_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_32 j, (t11PairRow_32_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_33 j, (t11PairRow_33_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_34 j, (t11PairRow_34_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_35 j, (t11PairRow_35_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_36 j, (t11PairRow_36_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_37 j, (t11PairRow_37_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_38 j, (t11PairRow_38_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_39 j, (t11PairRow_39_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_40 j, (t11PairRow_40_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_41 j, (t11PairRow_41_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_42 j, (t11PairRow_42_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_43 j, (t11PairRow_43_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_44 j, (t11PairRow_44_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_45 j, (t11PairRow_45_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_46 j, (t11PairRow_46_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_47 j, (t11PairRow_47_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_48 j, (t11PairRow_48_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_49 j, (t11PairRow_49_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_50 j, (t11PairRow_50_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_51 j, (t11PairRow_51_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_52 j, (t11PairRow_52_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_53 j, (t11PairRow_53_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_54 j, (t11PairRow_54_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_55 j, (t11PairRow_55_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_56 j, (t11PairRow_56_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_57 j, (t11PairRow_57_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_58 j, (t11PairRow_58_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_59 j, (t11PairRow_59_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_60 j, (t11PairRow_60_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_61 j, (t11PairRow_61_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_62 j, (t11PairRow_62_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_63 j, (t11PairRow_63_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_64 j, (t11PairRow_64_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_65 j, (t11PairRow_65_checked j).resolve_left hn⟩
  · intro j hn
    exact ⟨t11PairRow_66 j, (t11PairRow_66_checked j).resolve_left hn⟩

/-- Two arbitrary clique label sets admit the certified opposite-parity
closures whenever their union is not a clique. -/
theorem T11_clique_pair_witness (A B : Finset (Fin 11))
    (hA : T11.IsClique (A : Set (Fin 11))) (hB : T11.IsClique (B : Set (Fin 11)))
    (hAB : ¬T11.IsClique ((A ∪ B : Finset (Fin 11)) : Set (Fin 11))) :
    ∃ w : T11CliquePairWitness, w.Valid A B := by
  obtain ⟨i, rfl⟩ := t11Cliques_complete A hA
  obtain ⟨j, rfl⟩ := t11Cliques_complete B hB
  exact t11PairWitness_exists i j hAB

end TwoP3
