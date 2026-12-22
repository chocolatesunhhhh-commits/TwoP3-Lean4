import TwoP3Formal.NoTailPatternBase
namespace TwoP3
open NoTailIndexCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def heptaEvenRow_0_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_0_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 0 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_0_5 j).Valid (heptaConsecutiveSets 0) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_1_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_1, heptaEven_2, heptaEven_1, heptaEven_3, heptaEven_2, heptaEven_4, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_7, heptaEven_0, heptaEven_0, heptaEven_6]
private theorem heptaEvenRow_1_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 1 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_1_5 j).Valid (heptaConsecutiveSets 1) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_2_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_8, heptaEven_8, heptaEven_10, heptaEven_10, heptaEven_11, heptaEven_12, heptaEven_10, heptaEven_13, heptaEven_10, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_15, heptaEven_15, heptaEven_12, heptaEven_15]
private theorem heptaEvenRow_2_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 2 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_2_5 j).Valid (heptaConsecutiveSets 2) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_3_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_10, heptaEven_0, heptaEven_2, heptaEven_2, heptaEven_16, heptaEven_2, heptaEven_10, heptaEven_2, heptaEven_6, heptaEven_11, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_7, heptaEven_6, heptaEven_15, heptaEven_6]
private theorem heptaEvenRow_3_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 3 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_3_5 j).Valid (heptaConsecutiveSets 3) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_4_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_21, heptaEven_22, heptaEven_23, heptaEven_24, heptaEven_23, heptaEven_25, heptaEven_22, heptaEven_25, heptaEven_22, heptaEven_24, heptaEven_27, heptaEven_22, heptaEven_24]
private theorem heptaEvenRow_4_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 4 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_4_5 j).Valid (heptaConsecutiveSets 4) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_5_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_23, heptaEven_1, heptaEven_0, heptaEven_1, heptaEven_24, heptaEven_3, heptaEven_23, heptaEven_5, heptaEven_6, heptaEven_21, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_7, heptaEven_25, heptaEven_1, heptaEven_25, heptaEven_7, heptaEven_6, heptaEven_27, heptaEven_6]
private theorem heptaEvenRow_5_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 5 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_5_5 j).Valid (heptaConsecutiveSets 5) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_6_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_24, heptaEven_8, heptaEven_10, heptaEven_10, heptaEven_31, heptaEven_12, heptaEven_10, heptaEven_24, heptaEven_10, heptaEven_15, heptaEven_12, heptaEven_25, heptaEven_22, heptaEven_15, heptaEven_15, heptaEven_12, heptaEven_15]
private theorem heptaEvenRow_6_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 6 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_6_5 j).Valid (heptaConsecutiveSets 6) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_7_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_10, heptaEven_23, heptaEven_10, heptaEven_0, heptaEven_24, heptaEven_16, heptaEven_10, heptaEven_10, heptaEven_6, heptaEven_36, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_7, heptaEven_15, heptaEven_7, heptaEven_25, heptaEven_7, heptaEven_6, heptaEven_15, heptaEven_6]
private theorem heptaEvenRow_7_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 7 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_7_5 j).Valid (heptaConsecutiveSets 7) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_8_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_38, heptaEven_0, heptaEven_39, heptaEven_0, heptaEven_38, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_41, heptaEven_42, heptaEven_38, heptaEven_38, heptaEven_43, heptaEven_40, heptaEven_40, heptaEven_43]
private theorem heptaEvenRow_8_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 8 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_8_5 j).Valid (heptaConsecutiveSets 8) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_9_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_12, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_12, heptaEven_0, heptaEven_39, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_43, heptaEven_39, heptaEven_8, heptaEven_8, heptaEven_40, heptaEven_12, heptaEven_11, heptaEven_43, heptaEven_14, heptaEven_15, heptaEven_12, heptaEven_41, heptaEven_42, heptaEven_15, heptaEven_15, heptaEven_12, heptaEven_15]
private theorem heptaEvenRow_9_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 9 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_9_5 j).Valid (heptaConsecutiveSets 9) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_10_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_22, heptaEven_0, heptaEven_22, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_38, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_22, heptaEven_21, heptaEven_24, heptaEven_24, heptaEven_47, heptaEven_22, heptaEven_38, heptaEven_22, heptaEven_24, heptaEven_40, heptaEven_22, heptaEven_24]
private theorem heptaEvenRow_10_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 10 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_10_5 j).Valid (heptaConsecutiveSets 10) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_11_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_12, heptaEven_0, heptaEven_22, heptaEven_0, heptaEven_12, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_24, heptaEven_43, heptaEven_24, heptaEven_8, heptaEven_40, heptaEven_12, heptaEven_31, heptaEven_24, heptaEven_24, heptaEven_15, heptaEven_12, heptaEven_52, heptaEven_22, heptaEven_15, heptaEven_15, heptaEven_12, heptaEven_15]
private theorem heptaEvenRow_11_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 11 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_11_5 j).Valid (heptaConsecutiveSets 11) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_12_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_53, heptaEven_54, heptaEven_55, heptaEven_0, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_57, heptaEven_0, heptaEven_56, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_53, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_53, heptaEven_54, heptaEven_60, heptaEven_0, heptaEven_0, heptaEven_53, heptaEven_0]
private theorem heptaEvenRow_12_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 12 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_12_5 j).Valid (heptaConsecutiveSets 12) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_13_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_22, heptaEven_54, heptaEven_22, heptaEven_0, heptaEven_53, heptaEven_54, heptaEven_55, heptaEven_0, heptaEven_23, heptaEven_0, heptaEven_57, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_21, heptaEven_22, heptaEven_23, heptaEven_21, heptaEven_23, heptaEven_25, heptaEven_22, heptaEven_25, heptaEven_22, heptaEven_25, heptaEven_62, heptaEven_22, heptaEven_28]
private theorem heptaEvenRow_13_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 13 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_13_5 j).Valid (heptaConsecutiveSets 13) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_14_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_63, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_39, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_54, heptaEven_0, heptaEven_56, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_41, heptaEven_67, heptaEven_38, heptaEven_38, heptaEven_41, heptaEven_40, heptaEven_40, heptaEven_40]
private theorem heptaEvenRow_14_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 14 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_14_5 j).Valid (heptaConsecutiveSets 14) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_15_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_22, heptaEven_38, heptaEven_22, heptaEven_0, heptaEven_68, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_54, heptaEven_0, heptaEven_54, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_22, heptaEven_21, heptaEven_40, heptaEven_21, heptaEven_47, heptaEven_22, heptaEven_38, heptaEven_22, heptaEven_47, heptaEven_40, heptaEven_22, heptaEven_40]
private theorem heptaEvenRow_15_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 15 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_15_5 j).Valid (heptaConsecutiveSets 15) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_16_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_70, heptaEven_71, heptaEven_70, heptaEven_72, heptaEven_70, heptaEven_0, heptaEven_74, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_71, heptaEven_0, heptaEven_74, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_70, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_16_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 16 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_16_5 j).Valid (heptaConsecutiveSets 16) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_17_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_1, heptaEven_69, heptaEven_2, heptaEven_71, heptaEven_1, heptaEven_73, heptaEven_74, heptaEven_1, heptaEven_2, heptaEven_1, heptaEven_3, heptaEven_2, heptaEven_74, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_3, heptaEven_4, heptaEven_0, heptaEven_0, heptaEven_1, heptaEven_69, heptaEven_7, heptaEven_0, heptaEven_0, heptaEven_7]
private theorem heptaEvenRow_17_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 17 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_17_5 j).Valid (heptaConsecutiveSets 17) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_18_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_70, heptaEven_38, heptaEven_38, heptaEven_39, heptaEven_39, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_69, heptaEven_71, heptaEven_72, heptaEven_0, heptaEven_39, heptaEven_0, heptaEven_71, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_41, heptaEven_70, heptaEven_38, heptaEven_38, heptaEven_43, heptaEven_41, heptaEven_44, heptaEven_43]
private theorem heptaEvenRow_18_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 18 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_18_5 j).Valid (heptaConsecutiveSets 18) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_19_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_70, heptaEven_81, heptaEven_70, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_57, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_71, heptaEven_0, heptaEven_74, heptaEven_0, heptaEven_53, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_70, heptaEven_85, heptaEven_70, heptaEven_0, heptaEven_0, heptaEven_53, heptaEven_0]
private theorem heptaEvenRow_19_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 19 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_19_5 j).Valid (heptaConsecutiveSets 19) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_20_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_70, heptaEven_38, heptaEven_38, heptaEven_39, heptaEven_39, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_86, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_39, heptaEven_0, heptaEven_71, heptaEven_0, heptaEven_63, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_41, heptaEven_70, heptaEven_38, heptaEven_38, heptaEven_41, heptaEven_41, heptaEven_67, heptaEven_41]
private theorem heptaEvenRow_20_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 20 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_20_5 j).Valid (heptaConsecutiveSets 20) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_21_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_87, heptaEven_88, heptaEven_89, heptaEven_88, heptaEven_90, heptaEven_89, heptaEven_91, heptaEven_89, heptaEven_0, heptaEven_87, heptaEven_90, heptaEven_91, heptaEven_0, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_21_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 21 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_21_5 j).Valid (heptaConsecutiveSets 21) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_22_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_2, heptaEven_87, heptaEven_1, heptaEven_89, heptaEven_95, heptaEven_1, heptaEven_2, heptaEven_1, heptaEven_3, heptaEven_2, heptaEven_98, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_3, heptaEven_0, heptaEven_0, heptaEven_6]
private theorem heptaEvenRow_22_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 22 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_22_5 j).Valid (heptaConsecutiveSets 22) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_23_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_87, heptaEven_12, heptaEven_87, heptaEven_88, heptaEven_10, heptaEven_90, heptaEven_10, heptaEven_92, heptaEven_8, heptaEven_87, heptaEven_10, heptaEven_10, heptaEven_11, heptaEven_12, heptaEven_10, heptaEven_101, heptaEven_10, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_8, heptaEven_11, heptaEven_12, heptaEven_13]
private theorem heptaEvenRow_23_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 23 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_23_5 j).Valid (heptaConsecutiveSets 23) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_24_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_2, heptaEven_87, heptaEven_2, heptaEven_87, heptaEven_10, heptaEven_95, heptaEven_2, heptaEven_2, heptaEven_102, heptaEven_2, heptaEven_10, heptaEven_2, heptaEven_6, heptaEven_11, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_102, heptaEven_6, heptaEven_11, heptaEven_6]
private theorem heptaEvenRow_24_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 24 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_24_5 j).Valid (heptaConsecutiveSets 24) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_25_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_88, heptaEven_89, heptaEven_88, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_57, heptaEven_57, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_87, heptaEven_90, heptaEven_91, heptaEven_0, heptaEven_88, heptaEven_57, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_53, heptaEven_54, heptaEven_60, heptaEven_0, heptaEven_0, heptaEven_53, heptaEven_0]
private theorem heptaEvenRow_25_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 25 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_25_5 j).Valid (heptaConsecutiveSets 25) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_26_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_89, heptaEven_70, heptaEven_105, heptaEven_70, heptaEven_89, heptaEven_70, heptaEven_74, heptaEven_74, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_109, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_70, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_26_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 26 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_26_5 j).Valid (heptaConsecutiveSets 26) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_27_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_1, heptaEven_89, heptaEven_2, heptaEven_105, heptaEven_1, heptaEven_89, heptaEven_74, heptaEven_1, heptaEven_2, heptaEven_1, heptaEven_3, heptaEven_2, heptaEven_74, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_110, heptaEven_3, heptaEven_98, heptaEven_0, heptaEven_0, heptaEven_1, heptaEven_69, heptaEven_3, heptaEven_0, heptaEven_0, heptaEven_3]
private theorem heptaEvenRow_27_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 27 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_27_5 j).Valid (heptaConsecutiveSets 27) (heptaConsecutiveSets j) 5 := by
  decide +kernel

private def heptaEvenRow_28_5 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_70, heptaEven_89, heptaEven_70, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_57, heptaEven_57, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_111, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_88, heptaEven_57, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_70, heptaEven_81, heptaEven_70, heptaEven_0, heptaEven_0, heptaEven_53, heptaEven_0]
private theorem heptaEvenRow_28_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 28 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_28_5 j).Valid (heptaConsecutiveSets 28) (heptaConsecutiveSets j) 5 := by
  decide +kernel

theorem hepta_even_witness_5 (A B : Finset (Fin 7))
    (hA : HeptaConsecutiveSet A) (hB : HeptaConsecutiveSet B)
    (hU : ¬HeptaConsecutiveSet (A ∪ B)) :
    ∃ w : HeptaEvenWitness, w.Valid A B 5 := by
  obtain ⟨i, rfl⟩ := heptaConsecutiveSets_complete A hA
  obtain ⟨j, rfl⟩ := heptaConsecutiveSets_complete B hB
  fin_cases i
  · exact ⟨heptaEvenRow_0_5 j, (heptaEvenRow_0_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_1_5 j, (heptaEvenRow_1_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_2_5 j, (heptaEvenRow_2_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_3_5 j, (heptaEvenRow_3_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_4_5 j, (heptaEvenRow_4_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_5_5 j, (heptaEvenRow_5_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_6_5 j, (heptaEvenRow_6_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_7_5 j, (heptaEvenRow_7_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_8_5 j, (heptaEvenRow_8_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_9_5 j, (heptaEvenRow_9_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_10_5 j, (heptaEvenRow_10_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_11_5 j, (heptaEvenRow_11_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_12_5 j, (heptaEvenRow_12_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_13_5 j, (heptaEvenRow_13_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_14_5 j, (heptaEvenRow_14_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_15_5 j, (heptaEvenRow_15_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_16_5 j, (heptaEvenRow_16_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_17_5 j, (heptaEvenRow_17_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_18_5 j, (heptaEvenRow_18_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_19_5 j, (heptaEvenRow_19_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_20_5 j, (heptaEvenRow_20_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_21_5 j, (heptaEvenRow_21_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_22_5 j, (heptaEvenRow_22_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_23_5 j, (heptaEvenRow_23_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_24_5 j, (heptaEvenRow_24_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_25_5 j, (heptaEvenRow_25_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_26_5 j, (heptaEvenRow_26_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_27_5 j, (heptaEvenRow_27_5_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_28_5 j, (heptaEvenRow_28_5_valid j).resolve_left hU⟩

end TwoP3
