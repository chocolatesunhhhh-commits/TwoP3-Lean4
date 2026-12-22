import TwoP3Formal.NoTailPatternBase
namespace TwoP3
open NoTailIndexCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def heptaEvenRow_0_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_0_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 0 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_0_6 j).Valid (heptaConsecutiveSets 0) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_1_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_1, heptaEven_2, heptaEven_1, heptaEven_3, heptaEven_2, heptaEven_4, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_3, heptaEven_4, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_3, heptaEven_0, heptaEven_0, heptaEven_3]
private theorem heptaEvenRow_1_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 1 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_1_6 j).Valid (heptaConsecutiveSets 1) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_2_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_8, heptaEven_9, heptaEven_10, heptaEven_9, heptaEven_11, heptaEven_12, heptaEven_10, heptaEven_13, heptaEven_10, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_15, heptaEven_15, heptaEven_12, heptaEven_15]
private theorem heptaEvenRow_2_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 2 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_2_6 j).Valid (heptaConsecutiveSets 2) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_3_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_10, heptaEven_0, heptaEven_2, heptaEven_2, heptaEven_16, heptaEven_2, heptaEven_10, heptaEven_2, heptaEven_11, heptaEven_11, heptaEven_10, heptaEven_19, heptaEven_10, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_15, heptaEven_15, heptaEven_15, heptaEven_15]
private theorem heptaEvenRow_3_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 3 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_3_6 j).Valid (heptaConsecutiveSets 3) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_4_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_21, heptaEven_22, heptaEven_21, heptaEven_24, heptaEven_24, heptaEven_25, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_24, heptaEven_27, heptaEven_22, heptaEven_24]
private theorem heptaEvenRow_4_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 4 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_4_6 j).Valid (heptaConsecutiveSets 4) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_5_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_1, heptaEven_0, heptaEven_1, heptaEven_24, heptaEven_3, heptaEven_24, heptaEven_5, heptaEven_21, heptaEven_21, heptaEven_21, heptaEven_24, heptaEven_24, heptaEven_25, heptaEven_25, heptaEven_1, heptaEven_26, heptaEven_24, heptaEven_30, heptaEven_27, heptaEven_24]
private theorem heptaEvenRow_5_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 5 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_5_6 j).Valid (heptaConsecutiveSets 5) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_6_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_24, heptaEven_8, heptaEven_10, heptaEven_10, heptaEven_31, heptaEven_12, heptaEven_10, heptaEven_24, heptaEven_10, heptaEven_15, heptaEven_12, heptaEven_25, heptaEven_22, heptaEven_15, heptaEven_15, heptaEven_12, heptaEven_15]
private theorem heptaEvenRow_6_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 6 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_6_6 j).Valid (heptaConsecutiveSets 6) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_7_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_10, heptaEven_0, heptaEven_10, heptaEven_0, heptaEven_24, heptaEven_16, heptaEven_10, heptaEven_10, heptaEven_36, heptaEven_36, heptaEven_10, heptaEven_24, heptaEven_10, heptaEven_15, heptaEven_15, heptaEven_25, heptaEven_25, heptaEven_15, heptaEven_15, heptaEven_15, heptaEven_15]
private theorem heptaEvenRow_7_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 7 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_7_6 j).Valid (heptaConsecutiveSets 7) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_8_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_38, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_38, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_41, heptaEven_42, heptaEven_38, heptaEven_38, heptaEven_43, heptaEven_40, heptaEven_40, heptaEven_43]
private theorem heptaEvenRow_8_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 8 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_8_6 j).Valid (heptaConsecutiveSets 8) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_9_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_12, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_12, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_43, heptaEven_9, heptaEven_8, heptaEven_9, heptaEven_40, heptaEven_12, heptaEven_11, heptaEven_43, heptaEven_14, heptaEven_15, heptaEven_12, heptaEven_41, heptaEven_42, heptaEven_15, heptaEven_15, heptaEven_12, heptaEven_15]
private theorem heptaEvenRow_9_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 9 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_9_6 j).Valid (heptaConsecutiveSets 9) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_10_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_22, heptaEven_0, heptaEven_22, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_38, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_22, heptaEven_21, heptaEven_24, heptaEven_24, heptaEven_47, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_24, heptaEven_40, heptaEven_22, heptaEven_24]
private theorem heptaEvenRow_10_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 10 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_10_6 j).Valid (heptaConsecutiveSets 10) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_11_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_12, heptaEven_0, heptaEven_22, heptaEven_0, heptaEven_12, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_24, heptaEven_43, heptaEven_24, heptaEven_8, heptaEven_40, heptaEven_12, heptaEven_31, heptaEven_24, heptaEven_24, heptaEven_15, heptaEven_12, heptaEven_52, heptaEven_22, heptaEven_15, heptaEven_15, heptaEven_12, heptaEven_15]
private theorem heptaEvenRow_11_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 11 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_11_6 j).Valid (heptaConsecutiveSets 11) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_12_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_53, heptaEven_54, heptaEven_55, heptaEven_0, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_57, heptaEven_0, heptaEven_56, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_58, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_59, heptaEven_59, heptaEven_59, heptaEven_0, heptaEven_0, heptaEven_58, heptaEven_0]
private theorem heptaEvenRow_12_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 12 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_12_6 j).Valid (heptaConsecutiveSets 12) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_13_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_0, heptaEven_53, heptaEven_54, heptaEven_55, heptaEven_0, heptaEven_26, heptaEven_0, heptaEven_57, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_58, heptaEven_22, heptaEven_57, heptaEven_21, heptaEven_21, heptaEven_59, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_25, heptaEven_58, heptaEven_22, heptaEven_28]
private theorem heptaEvenRow_13_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 13 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_13_6 j).Valid (heptaConsecutiveSets 13) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_14_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_63, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_56, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_54, heptaEven_0, heptaEven_56, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_59, heptaEven_59, heptaEven_38, heptaEven_38, heptaEven_41, heptaEven_40, heptaEven_40, heptaEven_40]
private theorem heptaEvenRow_14_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 14 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_14_6 j).Valid (heptaConsecutiveSets 14) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_15_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_0, heptaEven_68, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_26, heptaEven_0, heptaEven_54, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_22, heptaEven_58, heptaEven_40, heptaEven_21, heptaEven_59, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_47, heptaEven_40, heptaEven_22, heptaEven_40]
private theorem heptaEvenRow_15_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 15 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_15_6 j).Valid (heptaConsecutiveSets 15) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_16_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_69, heptaEven_71, heptaEven_71, heptaEven_72, heptaEven_73, heptaEven_0, heptaEven_74, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_75, heptaEven_0, heptaEven_74, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_69, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_16_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 16 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_16_6 j).Valid (heptaConsecutiveSets 16) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_17_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_1, heptaEven_69, heptaEven_2, heptaEven_71, heptaEven_1, heptaEven_73, heptaEven_74, heptaEven_1, heptaEven_2, heptaEven_1, heptaEven_75, heptaEven_2, heptaEven_74, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_3, heptaEven_4, heptaEven_0, heptaEven_0, heptaEven_1, heptaEven_69, heptaEven_75, heptaEven_0, heptaEven_0, heptaEven_3]
private theorem heptaEvenRow_17_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 17 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_17_6 j).Valid (heptaConsecutiveSets 17) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_18_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_37, heptaEven_38, heptaEven_38, heptaEven_71, heptaEven_71, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_69, heptaEven_71, heptaEven_72, heptaEven_0, heptaEven_43, heptaEven_0, heptaEven_75, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_41, heptaEven_80, heptaEven_38, heptaEven_38, heptaEven_43, heptaEven_41, heptaEven_44, heptaEven_43]
private theorem heptaEvenRow_18_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 18 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_18_6 j).Valid (heptaConsecutiveSets 18) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_19_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_53, heptaEven_81, heptaEven_82, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_57, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_71, heptaEven_0, heptaEven_74, heptaEven_0, heptaEven_53, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_59, heptaEven_59, heptaEven_59, heptaEven_0, heptaEven_0, heptaEven_59, heptaEven_0]
private theorem heptaEvenRow_19_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 19 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_19_6 j).Valid (heptaConsecutiveSets 19) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_20_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_63, heptaEven_38, heptaEven_38, heptaEven_56, heptaEven_56, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_86, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_71, heptaEven_0, heptaEven_71, heptaEven_0, heptaEven_63, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_59, heptaEven_59, heptaEven_38, heptaEven_38, heptaEven_41, heptaEven_59, heptaEven_59, heptaEven_41]
private theorem heptaEvenRow_20_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 20 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_20_6 j).Valid (heptaConsecutiveSets 20) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_21_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_87, heptaEven_87, heptaEven_89, heptaEven_89, heptaEven_90, heptaEven_89, heptaEven_91, heptaEven_89, heptaEven_0, heptaEven_93, heptaEven_93, heptaEven_93, heptaEven_0, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_93, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_21_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 21 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_21_6 j).Valid (heptaConsecutiveSets 21) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_22_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_2, heptaEven_87, heptaEven_1, heptaEven_89, heptaEven_95, heptaEven_1, heptaEven_2, heptaEven_1, heptaEven_93, heptaEven_2, heptaEven_93, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_99, heptaEven_93, heptaEven_93, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_3, heptaEven_0, heptaEven_0, heptaEven_3]
private theorem heptaEvenRow_22_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 22 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_22_6 j).Valid (heptaConsecutiveSets 22) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_23_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_9, heptaEven_12, heptaEven_87, heptaEven_87, heptaEven_10, heptaEven_90, heptaEven_9, heptaEven_92, heptaEven_93, heptaEven_9, heptaEven_10, heptaEven_9, heptaEven_11, heptaEven_12, heptaEven_10, heptaEven_93, heptaEven_10, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_8, heptaEven_11, heptaEven_12, heptaEven_13]
private theorem heptaEvenRow_23_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 23 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_23_6 j).Valid (heptaConsecutiveSets 23) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_24_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_2, heptaEven_9, heptaEven_2, heptaEven_87, heptaEven_10, heptaEven_95, heptaEven_2, heptaEven_2, heptaEven_93, heptaEven_2, heptaEven_10, heptaEven_2, heptaEven_11, heptaEven_11, heptaEven_10, heptaEven_93, heptaEven_10, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_102, heptaEven_11, heptaEven_11, heptaEven_19]
private theorem heptaEvenRow_24_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 24 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_24_6 j).Valid (heptaConsecutiveSets 24) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_25_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_53, heptaEven_89, heptaEven_89, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_57, heptaEven_57, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_87, heptaEven_90, heptaEven_91, heptaEven_0, heptaEven_58, heptaEven_57, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_53, heptaEven_54, heptaEven_60, heptaEven_0, heptaEven_0, heptaEven_58, heptaEven_0]
private theorem heptaEvenRow_25_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 25 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_25_6 j).Valid (heptaConsecutiveSets 25) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_26_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_89, heptaEven_89, heptaEven_105, heptaEven_106, heptaEven_89, heptaEven_89, heptaEven_74, heptaEven_74, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_75, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_93, heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_69, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_26_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 26 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_26_6 j).Valid (heptaConsecutiveSets 26) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_27_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_1, heptaEven_89, heptaEven_2, heptaEven_105, heptaEven_1, heptaEven_89, heptaEven_74, heptaEven_1, heptaEven_2, heptaEven_1, heptaEven_75, heptaEven_2, heptaEven_74, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_110, heptaEven_93, heptaEven_93, heptaEven_0, heptaEven_0, heptaEven_1, heptaEven_69, heptaEven_75, heptaEven_0, heptaEven_0, heptaEven_3]
private theorem heptaEvenRow_27_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 27 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_27_6 j).Valid (heptaConsecutiveSets 27) (heptaConsecutiveSets j) 6 := by
  decide +kernel

private def heptaEvenRow_28_6 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_53, heptaEven_89, heptaEven_89, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_57, heptaEven_57, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_111, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_53, heptaEven_57, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_53, heptaEven_81, heptaEven_82, heptaEven_0, heptaEven_0, heptaEven_53, heptaEven_0]
private theorem heptaEvenRow_28_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 28 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_28_6 j).Valid (heptaConsecutiveSets 28) (heptaConsecutiveSets j) 6 := by
  decide +kernel

theorem hepta_even_witness_6 (A B : Finset (Fin 7))
    (hA : HeptaConsecutiveSet A) (hB : HeptaConsecutiveSet B)
    (hU : ¬HeptaConsecutiveSet (A ∪ B)) :
    ∃ w : HeptaEvenWitness, w.Valid A B 6 := by
  obtain ⟨i, rfl⟩ := heptaConsecutiveSets_complete A hA
  obtain ⟨j, rfl⟩ := heptaConsecutiveSets_complete B hB
  fin_cases i
  · exact ⟨heptaEvenRow_0_6 j, (heptaEvenRow_0_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_1_6 j, (heptaEvenRow_1_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_2_6 j, (heptaEvenRow_2_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_3_6 j, (heptaEvenRow_3_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_4_6 j, (heptaEvenRow_4_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_5_6 j, (heptaEvenRow_5_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_6_6 j, (heptaEvenRow_6_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_7_6 j, (heptaEvenRow_7_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_8_6 j, (heptaEvenRow_8_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_9_6 j, (heptaEvenRow_9_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_10_6 j, (heptaEvenRow_10_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_11_6 j, (heptaEvenRow_11_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_12_6 j, (heptaEvenRow_12_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_13_6 j, (heptaEvenRow_13_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_14_6 j, (heptaEvenRow_14_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_15_6 j, (heptaEvenRow_15_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_16_6 j, (heptaEvenRow_16_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_17_6 j, (heptaEvenRow_17_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_18_6 j, (heptaEvenRow_18_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_19_6 j, (heptaEvenRow_19_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_20_6 j, (heptaEvenRow_20_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_21_6 j, (heptaEvenRow_21_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_22_6 j, (heptaEvenRow_22_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_23_6 j, (heptaEvenRow_23_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_24_6 j, (heptaEvenRow_24_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_25_6 j, (heptaEvenRow_25_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_26_6 j, (heptaEvenRow_26_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_27_6 j, (heptaEvenRow_27_6_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_28_6 j, (heptaEvenRow_28_6_valid j).resolve_left hU⟩

end TwoP3
