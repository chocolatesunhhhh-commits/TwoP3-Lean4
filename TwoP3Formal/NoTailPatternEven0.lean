import TwoP3Formal.NoTailPatternBase
namespace TwoP3
open NoTailIndexCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def heptaEvenRow_0_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_0_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 0 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_0_0 j).Valid (heptaConsecutiveSets 0) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_1_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_2, heptaEven_2, heptaEven_3, heptaEven_2, heptaEven_4, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_3, heptaEven_0, heptaEven_0, heptaEven_6]
private theorem heptaEvenRow_1_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 1 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_1_0 j).Valid (heptaConsecutiveSets 1) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_2_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_8, heptaEven_9, heptaEven_10, heptaEven_9, heptaEven_11, heptaEven_11, heptaEven_10, heptaEven_13, heptaEven_10, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_8, heptaEven_11, heptaEven_11, heptaEven_13]
private theorem heptaEvenRow_2_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 2 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_2_0 j).Valid (heptaConsecutiveSets 2) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_3_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_10, heptaEven_0, heptaEven_2, heptaEven_2, heptaEven_16, heptaEven_2, heptaEven_10, heptaEven_2, heptaEven_6, heptaEven_11, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_20, heptaEven_6, heptaEven_11, heptaEven_6]
private theorem heptaEvenRow_3_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 3 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_3_0 j).Valid (heptaConsecutiveSets 3) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_4_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_21, heptaEven_22, heptaEven_23, heptaEven_24, heptaEven_23, heptaEven_25, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_24, heptaEven_27, heptaEven_22, heptaEven_24]
private theorem heptaEvenRow_4_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 4 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_4_0 j).Valid (heptaConsecutiveSets 4) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_5_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_23, heptaEven_26, heptaEven_0, heptaEven_0, heptaEven_24, heptaEven_3, heptaEven_23, heptaEven_5, heptaEven_6, heptaEven_21, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_25, heptaEven_25, heptaEven_26, heptaEven_26, heptaEven_24, heptaEven_6, heptaEven_27, heptaEven_6]
private theorem heptaEvenRow_5_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 5 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_5_0 j).Valid (heptaConsecutiveSets 5) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_6_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_24, heptaEven_8, heptaEven_10, heptaEven_10, heptaEven_31, heptaEven_22, heptaEven_10, heptaEven_24, heptaEven_10, heptaEven_25, heptaEven_22, heptaEven_25, heptaEven_22, heptaEven_24, heptaEven_35, heptaEven_22, heptaEven_24]
private theorem heptaEvenRow_6_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 6 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_6_0 j).Valid (heptaConsecutiveSets 6) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_7_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_10, heptaEven_23, heptaEven_10, heptaEven_0, heptaEven_24, heptaEven_16, heptaEven_10, heptaEven_10, heptaEven_6, heptaEven_36, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_25, heptaEven_25, heptaEven_25, heptaEven_25, heptaEven_24, heptaEven_6, heptaEven_35, heptaEven_6]
private theorem heptaEvenRow_7_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 7 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_7_0 j).Valid (heptaConsecutiveSets 7) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_8_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_38, heptaEven_0, heptaEven_39, heptaEven_0, heptaEven_38, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_41, heptaEven_42, heptaEven_38, heptaEven_38, heptaEven_41, heptaEven_40, heptaEven_40, heptaEven_40]
private theorem heptaEvenRow_8_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 8 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_8_0 j).Valid (heptaConsecutiveSets 8) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_9_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_9, heptaEven_0, heptaEven_39, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_8, heptaEven_9, heptaEven_8, heptaEven_9, heptaEven_40, heptaEven_40, heptaEven_11, heptaEven_40, heptaEven_14, heptaEven_41, heptaEven_46, heptaEven_41, heptaEven_42, heptaEven_41, heptaEven_40, heptaEven_40, heptaEven_40]
private theorem heptaEvenRow_9_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 9 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_9_0 j).Valid (heptaConsecutiveSets 9) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_10_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_22, heptaEven_0, heptaEven_22, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_38, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_22, heptaEven_21, heptaEven_24, heptaEven_24, heptaEven_47, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_24, heptaEven_40, heptaEven_22, heptaEven_24]
private theorem heptaEvenRow_10_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 10 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_10_0 j).Valid (heptaConsecutiveSets 10) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_11_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_22, heptaEven_0, heptaEven_22, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_24, heptaEven_8, heptaEven_24, heptaEven_8, heptaEven_40, heptaEven_22, heptaEven_31, heptaEven_24, heptaEven_24, heptaEven_52, heptaEven_22, heptaEven_52, heptaEven_22, heptaEven_24, heptaEven_40, heptaEven_22, heptaEven_24]
private theorem heptaEvenRow_11_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 11 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_11_0 j).Valid (heptaConsecutiveSets 11) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_12_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_53, heptaEven_54, heptaEven_55, heptaEven_0, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_54, heptaEven_0, heptaEven_56, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_58, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_59, heptaEven_59, heptaEven_59, heptaEven_0, heptaEven_0, heptaEven_58, heptaEven_0]
private theorem heptaEvenRow_12_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 12 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_12_0 j).Valid (heptaConsecutiveSets 12) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_13_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_0, heptaEven_53, heptaEven_54, heptaEven_55, heptaEven_0, heptaEven_26, heptaEven_0, heptaEven_54, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_58, heptaEven_22, heptaEven_23, heptaEven_21, heptaEven_23, heptaEven_59, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_25, heptaEven_58, heptaEven_22, heptaEven_28]
private theorem heptaEvenRow_13_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 13 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_13_0 j).Valid (heptaConsecutiveSets 13) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_14_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_63, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_39, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_54, heptaEven_0, heptaEven_56, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_59, heptaEven_59, heptaEven_38, heptaEven_38, heptaEven_41, heptaEven_40, heptaEven_40, heptaEven_40]
private theorem heptaEvenRow_14_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 14 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_14_0 j).Valid (heptaConsecutiveSets 14) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_15_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_0, heptaEven_68, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_26, heptaEven_0, heptaEven_54, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_40, heptaEven_22, heptaEven_58, heptaEven_40, heptaEven_21, heptaEven_59, heptaEven_22, heptaEven_26, heptaEven_22, heptaEven_47, heptaEven_40, heptaEven_22, heptaEven_40]
private theorem heptaEvenRow_15_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 15 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_15_0 j).Valid (heptaConsecutiveSets 15) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_16_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_70, heptaEven_71, heptaEven_70, heptaEven_72, heptaEven_70, heptaEven_0, heptaEven_74, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_75, heptaEven_0, heptaEven_74, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_76, heptaEven_70, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_16_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 16 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_16_0 j).Valid (heptaConsecutiveSets 16) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_17_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_69, heptaEven_2, heptaEven_71, heptaEven_2, heptaEven_73, heptaEven_74, heptaEven_74, heptaEven_2, heptaEven_2, heptaEven_75, heptaEven_2, heptaEven_74, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_3, heptaEven_4, heptaEven_0, heptaEven_0, heptaEven_76, heptaEven_76, heptaEven_75, heptaEven_0, heptaEven_0, heptaEven_3]
private theorem heptaEvenRow_17_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 17 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_17_0 j).Valid (heptaConsecutiveSets 17) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_18_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_70, heptaEven_38, heptaEven_38, heptaEven_39, heptaEven_39, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_69, heptaEven_71, heptaEven_72, heptaEven_0, heptaEven_39, heptaEven_0, heptaEven_75, heptaEven_0, heptaEven_37, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_76, heptaEven_70, heptaEven_38, heptaEven_38, heptaEven_75, heptaEven_41, heptaEven_44, heptaEven_41]
private theorem heptaEvenRow_18_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 18 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_18_0 j).Valid (heptaConsecutiveSets 18) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_19_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_70, heptaEven_81, heptaEven_70, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_74, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_71, heptaEven_0, heptaEven_74, heptaEven_0, heptaEven_53, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_59, heptaEven_59, heptaEven_59, heptaEven_0, heptaEven_0, heptaEven_59, heptaEven_0]
private theorem heptaEvenRow_19_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 19 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_19_0 j).Valid (heptaConsecutiveSets 19) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_20_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_70, heptaEven_38, heptaEven_38, heptaEven_39, heptaEven_39, heptaEven_38, heptaEven_38, heptaEven_0, heptaEven_86, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_39, heptaEven_0, heptaEven_71, heptaEven_0, heptaEven_63, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_59, heptaEven_59, heptaEven_38, heptaEven_38, heptaEven_76, heptaEven_59, heptaEven_59, heptaEven_41]
private theorem heptaEvenRow_20_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 20 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_20_0 j).Valid (heptaConsecutiveSets 20) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_21_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_87, heptaEven_87, heptaEven_87, heptaEven_87, heptaEven_90, heptaEven_90, heptaEven_91, heptaEven_92, heptaEven_0, heptaEven_93, heptaEven_93, heptaEven_93, heptaEven_0, heptaEven_0, heptaEven_94, heptaEven_0, heptaEven_93, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_21_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 21 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_21_0 j).Valid (heptaConsecutiveSets 21) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_22_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_2, heptaEven_87, heptaEven_2, heptaEven_87, heptaEven_95, heptaEven_96, heptaEven_2, heptaEven_2, heptaEven_93, heptaEven_2, heptaEven_93, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_3, heptaEven_0, heptaEven_0, heptaEven_6]
private theorem heptaEvenRow_22_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 22 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_22_0 j).Valid (heptaConsecutiveSets 22) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_23_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_9, heptaEven_9, heptaEven_87, heptaEven_87, heptaEven_10, heptaEven_90, heptaEven_9, heptaEven_92, heptaEven_93, heptaEven_9, heptaEven_10, heptaEven_9, heptaEven_94, heptaEven_94, heptaEven_10, heptaEven_93, heptaEven_10, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_8, heptaEven_11, heptaEven_11, heptaEven_13]
private theorem heptaEvenRow_23_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 23 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_23_0 j).Valid (heptaConsecutiveSets 23) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_24_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_2, heptaEven_9, heptaEven_2, heptaEven_87, heptaEven_10, heptaEven_95, heptaEven_2, heptaEven_2, heptaEven_93, heptaEven_2, heptaEven_10, heptaEven_2, heptaEven_6, heptaEven_94, heptaEven_6, heptaEven_6, heptaEven_6, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_102, heptaEven_6, heptaEven_11, heptaEven_6]
private theorem heptaEvenRow_24_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 24 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_24_0 j).Valid (heptaConsecutiveSets 24) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_25_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_53, heptaEven_54, heptaEven_103, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_90, heptaEven_90, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_87, heptaEven_90, heptaEven_91, heptaEven_0, heptaEven_58, heptaEven_58, heptaEven_0, heptaEven_94, heptaEven_0, heptaEven_53, heptaEven_54, heptaEven_60, heptaEven_0, heptaEven_0, heptaEven_58, heptaEven_0]
private theorem heptaEvenRow_25_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 25 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_25_0 j).Valid (heptaConsecutiveSets 25) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_26_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_70, heptaEven_105, heptaEven_70, heptaEven_107, heptaEven_70, heptaEven_74, heptaEven_74, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_75, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_93, heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_70, heptaEven_0, heptaEven_0, heptaEven_0, heptaEven_0]
private theorem heptaEvenRow_26_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 26 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_26_0 j).Valid (heptaConsecutiveSets 26) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_27_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_69, heptaEven_2, heptaEven_105, heptaEven_2, heptaEven_107, heptaEven_74, heptaEven_74, heptaEven_2, heptaEven_2, heptaEven_75, heptaEven_2, heptaEven_74, heptaEven_2, heptaEven_0, heptaEven_0, heptaEven_110, heptaEven_93, heptaEven_93, heptaEven_0, heptaEven_0, heptaEven_69, heptaEven_69, heptaEven_75, heptaEven_0, heptaEven_0, heptaEven_3]
private theorem heptaEvenRow_27_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 27 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_27_0 j).Valid (heptaConsecutiveSets 27) (heptaConsecutiveSets j) 0 := by
  decide +kernel

private def heptaEvenRow_28_0 : Fin 29 → HeptaEvenWitness :=
  ![heptaEven_0, heptaEven_70, heptaEven_81, heptaEven_70, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_56, heptaEven_74, heptaEven_74, heptaEven_56, heptaEven_56, heptaEven_0, heptaEven_111, heptaEven_74, heptaEven_74, heptaEven_0, heptaEven_53, heptaEven_90, heptaEven_0, heptaEven_90, heptaEven_0, heptaEven_70, heptaEven_81, heptaEven_70, heptaEven_0, heptaEven_0, heptaEven_53, heptaEven_0]
private theorem heptaEvenRow_28_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 28 ∪ heptaConsecutiveSets j) ∨
      (heptaEvenRow_28_0 j).Valid (heptaConsecutiveSets 28) (heptaConsecutiveSets j) 0 := by
  decide +kernel

theorem hepta_even_witness_0 (A B : Finset (Fin 7))
    (hA : HeptaConsecutiveSet A) (hB : HeptaConsecutiveSet B)
    (hU : ¬HeptaConsecutiveSet (A ∪ B)) :
    ∃ w : HeptaEvenWitness, w.Valid A B 0 := by
  obtain ⟨i, rfl⟩ := heptaConsecutiveSets_complete A hA
  obtain ⟨j, rfl⟩ := heptaConsecutiveSets_complete B hB
  fin_cases i
  · exact ⟨heptaEvenRow_0_0 j, (heptaEvenRow_0_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_1_0 j, (heptaEvenRow_1_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_2_0 j, (heptaEvenRow_2_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_3_0 j, (heptaEvenRow_3_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_4_0 j, (heptaEvenRow_4_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_5_0 j, (heptaEvenRow_5_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_6_0 j, (heptaEvenRow_6_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_7_0 j, (heptaEvenRow_7_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_8_0 j, (heptaEvenRow_8_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_9_0 j, (heptaEvenRow_9_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_10_0 j, (heptaEvenRow_10_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_11_0 j, (heptaEvenRow_11_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_12_0 j, (heptaEvenRow_12_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_13_0 j, (heptaEvenRow_13_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_14_0 j, (heptaEvenRow_14_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_15_0 j, (heptaEvenRow_15_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_16_0 j, (heptaEvenRow_16_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_17_0 j, (heptaEvenRow_17_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_18_0 j, (heptaEvenRow_18_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_19_0 j, (heptaEvenRow_19_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_20_0 j, (heptaEvenRow_20_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_21_0 j, (heptaEvenRow_21_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_22_0 j, (heptaEvenRow_22_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_23_0 j, (heptaEvenRow_23_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_24_0 j, (heptaEvenRow_24_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_25_0 j, (heptaEvenRow_25_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_26_0 j, (heptaEvenRow_26_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_27_0 j, (heptaEvenRow_27_0_valid j).resolve_left hU⟩
  · exact ⟨heptaEvenRow_28_0 j, (heptaEvenRow_28_0_valid j).resolve_left hU⟩

end TwoP3
