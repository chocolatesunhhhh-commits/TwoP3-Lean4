import TwoP3Formal.NoTailPatternBase
namespace TwoP3
open NoTailIndexCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def heptaCommonRow_0 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0]
private theorem heptaCommonRow_0_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 0 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_0 j).Valid (heptaConsecutiveSets 0) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_1 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_1, heptaCommon_0, heptaCommon_2, heptaCommon_3, heptaCommon_4, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_3, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_3, heptaCommon_0, heptaCommon_0, heptaCommon_3]
private theorem heptaCommonRow_1_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 1 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_1 j).Valid (heptaConsecutiveSets 1) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_2 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_5, heptaCommon_6, heptaCommon_5, heptaCommon_7, heptaCommon_8, heptaCommon_9, heptaCommon_8, heptaCommon_5, heptaCommon_5, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_5, heptaCommon_8, heptaCommon_9, heptaCommon_5]
private theorem heptaCommonRow_2_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 2 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_2 j).Valid (heptaConsecutiveSets 2) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_3 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_1, heptaCommon_1, heptaCommon_2, heptaCommon_2, heptaCommon_3, heptaCommon_4, heptaCommon_1, heptaCommon_2, heptaCommon_9, heptaCommon_9, heptaCommon_1, heptaCommon_3, heptaCommon_1, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_3, heptaCommon_9, heptaCommon_9, heptaCommon_3]
private theorem heptaCommonRow_3_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 3 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_3 j).Valid (heptaConsecutiveSets 3) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_4 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_10, heptaCommon_11, heptaCommon_10, heptaCommon_10, heptaCommon_10, heptaCommon_12, heptaCommon_13, heptaCommon_12, heptaCommon_14, heptaCommon_12, heptaCommon_10, heptaCommon_11, heptaCommon_10]
private theorem heptaCommonRow_4_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 4 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_4 j).Valid (heptaConsecutiveSets 4) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_5 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_2, heptaCommon_0, heptaCommon_2, heptaCommon_4, heptaCommon_4, heptaCommon_0, heptaCommon_0, heptaCommon_11, heptaCommon_11, heptaCommon_0, heptaCommon_15, heptaCommon_0, heptaCommon_13, heptaCommon_13, heptaCommon_14, heptaCommon_14, heptaCommon_4, heptaCommon_11, heptaCommon_11, heptaCommon_11]
private theorem heptaCommonRow_5_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 5 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_5 j).Valid (heptaConsecutiveSets 5) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_6 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_6, heptaCommon_6, heptaCommon_7, heptaCommon_7, heptaCommon_8, heptaCommon_9, heptaCommon_8, heptaCommon_6, heptaCommon_7, heptaCommon_12, heptaCommon_14, heptaCommon_12, heptaCommon_14, heptaCommon_6, heptaCommon_8, heptaCommon_9, heptaCommon_6]
private theorem heptaCommonRow_6_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 6 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_6 j).Valid (heptaConsecutiveSets 6) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_7 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_2, heptaCommon_2, heptaCommon_2, heptaCommon_2, heptaCommon_4, heptaCommon_4, heptaCommon_2, heptaCommon_2, heptaCommon_9, heptaCommon_9, heptaCommon_16, heptaCommon_15, heptaCommon_15, heptaCommon_14, heptaCommon_14, heptaCommon_14, heptaCommon_14, heptaCommon_4, heptaCommon_9, heptaCommon_9, heptaCommon_6]
private theorem heptaCommonRow_7_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 7 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_7 j).Valid (heptaConsecutiveSets 7) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_8 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_17, heptaCommon_0, heptaCommon_18, heptaCommon_0, heptaCommon_17, heptaCommon_0, heptaCommon_19, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_17, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_20, heptaCommon_17, heptaCommon_21, heptaCommon_18, heptaCommon_20, heptaCommon_20, heptaCommon_17, heptaCommon_20]
private theorem heptaCommonRow_8_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 8 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_8 j).Valid (heptaConsecutiveSets 8) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_9 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_18, heptaCommon_0, heptaCommon_18, heptaCommon_0, heptaCommon_19, heptaCommon_0, heptaCommon_19, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_5, heptaCommon_7, heptaCommon_5, heptaCommon_7, heptaCommon_8, heptaCommon_16, heptaCommon_8, heptaCommon_5, heptaCommon_5, heptaCommon_21, heptaCommon_18, heptaCommon_21, heptaCommon_18, heptaCommon_5, heptaCommon_8, heptaCommon_18, heptaCommon_5]
private theorem heptaCommonRow_9_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 9 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_9 j).Valid (heptaConsecutiveSets 9) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_10 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_17, heptaCommon_0, heptaCommon_19, heptaCommon_0, heptaCommon_17, heptaCommon_0, heptaCommon_19, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_10, heptaCommon_22, heptaCommon_10, heptaCommon_10, heptaCommon_10, heptaCommon_12, heptaCommon_13, heptaCommon_12, heptaCommon_14, heptaCommon_12, heptaCommon_10, heptaCommon_22, heptaCommon_10]
private theorem heptaCommonRow_10_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 10 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_10 j).Valid (heptaConsecutiveSets 10) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_11 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_19, heptaCommon_0, heptaCommon_19, heptaCommon_0, heptaCommon_19, heptaCommon_0, heptaCommon_19, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_7, heptaCommon_7, heptaCommon_7, heptaCommon_7, heptaCommon_8, heptaCommon_16, heptaCommon_8, heptaCommon_7, heptaCommon_7, heptaCommon_12, heptaCommon_14, heptaCommon_12, heptaCommon_14, heptaCommon_12, heptaCommon_8, heptaCommon_22, heptaCommon_8]
private theorem heptaCommonRow_11_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 11 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_11 j).Valid (heptaConsecutiveSets 11) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_12 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_23, heptaCommon_24, heptaCommon_23, heptaCommon_0, heptaCommon_25, heptaCommon_26, heptaCommon_25, heptaCommon_0, heptaCommon_24, heptaCommon_0, heptaCommon_27, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_23, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_23, heptaCommon_24, heptaCommon_23, heptaCommon_0, heptaCommon_0, heptaCommon_23, heptaCommon_0]
private theorem heptaCommonRow_12_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 12 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_12 j).Valid (heptaConsecutiveSets 12) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_13 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_25, heptaCommon_26, heptaCommon_25, heptaCommon_0, heptaCommon_25, heptaCommon_26, heptaCommon_25, heptaCommon_0, heptaCommon_27, heptaCommon_0, heptaCommon_27, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_10, heptaCommon_11, heptaCommon_10, heptaCommon_10, heptaCommon_10, heptaCommon_12, heptaCommon_13, heptaCommon_12, heptaCommon_25, heptaCommon_12, heptaCommon_10, heptaCommon_11, heptaCommon_10]
private theorem heptaCommonRow_13_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 13 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_13 j).Valid (heptaConsecutiveSets 13) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_14 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_17, heptaCommon_24, heptaCommon_18, heptaCommon_0, heptaCommon_17, heptaCommon_27, heptaCommon_19, heptaCommon_0, heptaCommon_24, heptaCommon_0, heptaCommon_27, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_17, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_20, heptaCommon_17, heptaCommon_28, heptaCommon_18, heptaCommon_20, heptaCommon_20, heptaCommon_17, heptaCommon_20]
private theorem heptaCommonRow_14_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 14 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_14 j).Valid (heptaConsecutiveSets 14) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_15 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_17, heptaCommon_27, heptaCommon_19, heptaCommon_0, heptaCommon_17, heptaCommon_27, heptaCommon_19, heptaCommon_0, heptaCommon_27, heptaCommon_0, heptaCommon_27, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_10, heptaCommon_17, heptaCommon_10, heptaCommon_10, heptaCommon_10, heptaCommon_12, heptaCommon_13, heptaCommon_12, heptaCommon_19, heptaCommon_12, heptaCommon_10, heptaCommon_13, heptaCommon_10]
private theorem heptaCommonRow_15_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 15 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_15 j).Valid (heptaConsecutiveSets 15) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_16 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_29, heptaCommon_30, heptaCommon_31, heptaCommon_32, heptaCommon_29, heptaCommon_30, heptaCommon_0, heptaCommon_29, heptaCommon_31, heptaCommon_29, heptaCommon_0, heptaCommon_31, heptaCommon_0, heptaCommon_31, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_29, heptaCommon_30, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0]
private theorem heptaCommonRow_16_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 16 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_16 j).Valid (heptaConsecutiveSets 16) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_17 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_30, heptaCommon_30, heptaCommon_32, heptaCommon_32, heptaCommon_30, heptaCommon_30, heptaCommon_0, heptaCommon_1, heptaCommon_0, heptaCommon_33, heptaCommon_3, heptaCommon_15, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_3, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_30, heptaCommon_30, heptaCommon_3, heptaCommon_0, heptaCommon_0, heptaCommon_3]
private theorem heptaCommonRow_17_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 17 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_17 j).Valid (heptaConsecutiveSets 17) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_18 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_17, heptaCommon_29, heptaCommon_18, heptaCommon_31, heptaCommon_17, heptaCommon_29, heptaCommon_33, heptaCommon_0, heptaCommon_29, heptaCommon_31, heptaCommon_29, heptaCommon_0, heptaCommon_31, heptaCommon_0, heptaCommon_31, heptaCommon_0, heptaCommon_17, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_20, heptaCommon_17, heptaCommon_21, heptaCommon_18, heptaCommon_20, heptaCommon_20, heptaCommon_17, heptaCommon_20]
private theorem heptaCommonRow_18_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 18 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_18 j).Valid (heptaConsecutiveSets 18) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_19 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_23, heptaCommon_24, heptaCommon_23, heptaCommon_31, heptaCommon_34, heptaCommon_26, heptaCommon_34, heptaCommon_0, heptaCommon_24, heptaCommon_31, heptaCommon_27, heptaCommon_0, heptaCommon_31, heptaCommon_0, heptaCommon_31, heptaCommon_0, heptaCommon_23, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_23, heptaCommon_24, heptaCommon_23, heptaCommon_0, heptaCommon_0, heptaCommon_23, heptaCommon_0]
private theorem heptaCommonRow_19_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 19 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_19 j).Valid (heptaConsecutiveSets 19) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_20 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_17, heptaCommon_24, heptaCommon_18, heptaCommon_31, heptaCommon_17, heptaCommon_27, heptaCommon_34, heptaCommon_0, heptaCommon_24, heptaCommon_31, heptaCommon_27, heptaCommon_0, heptaCommon_31, heptaCommon_0, heptaCommon_31, heptaCommon_0, heptaCommon_17, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_20, heptaCommon_17, heptaCommon_24, heptaCommon_18, heptaCommon_20, heptaCommon_20, heptaCommon_17, heptaCommon_20]
private theorem heptaCommonRow_20_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 20 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_20 j).Valid (heptaConsecutiveSets 20) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_21 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_35, heptaCommon_36, heptaCommon_35, heptaCommon_37, heptaCommon_38, heptaCommon_39, heptaCommon_35, heptaCommon_35, heptaCommon_0, heptaCommon_35, heptaCommon_38, heptaCommon_35, heptaCommon_0, heptaCommon_0, heptaCommon_38, heptaCommon_0, heptaCommon_38, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0]
private theorem heptaCommonRow_21_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 21 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_21 j).Valid (heptaConsecutiveSets 21) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_22 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_36, heptaCommon_36, heptaCommon_37, heptaCommon_37, heptaCommon_0, heptaCommon_1, heptaCommon_0, heptaCommon_2, heptaCommon_3, heptaCommon_4, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_3, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_3, heptaCommon_0, heptaCommon_0, heptaCommon_3]
private theorem heptaCommonRow_22_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 22 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_22 j).Valid (heptaConsecutiveSets 22) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_23 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_35, heptaCommon_37, heptaCommon_35, heptaCommon_37, heptaCommon_39, heptaCommon_39, heptaCommon_35, heptaCommon_35, heptaCommon_5, heptaCommon_6, heptaCommon_5, heptaCommon_35, heptaCommon_8, heptaCommon_9, heptaCommon_8, heptaCommon_5, heptaCommon_5, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_5, heptaCommon_8, heptaCommon_9, heptaCommon_5]
private theorem heptaCommonRow_23_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 23 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_23 j).Valid (heptaConsecutiveSets 23) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_24 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_37, heptaCommon_37, heptaCommon_37, heptaCommon_37, heptaCommon_1, heptaCommon_1, heptaCommon_2, heptaCommon_2, heptaCommon_3, heptaCommon_4, heptaCommon_1, heptaCommon_2, heptaCommon_9, heptaCommon_9, heptaCommon_1, heptaCommon_3, heptaCommon_1, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_3, heptaCommon_9, heptaCommon_9, heptaCommon_3]
private theorem heptaCommonRow_24_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 24 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_24 j).Valid (heptaConsecutiveSets 24) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_25 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_23, heptaCommon_24, heptaCommon_23, heptaCommon_35, heptaCommon_25, heptaCommon_26, heptaCommon_25, heptaCommon_38, heptaCommon_24, heptaCommon_35, heptaCommon_35, heptaCommon_0, heptaCommon_35, heptaCommon_38, heptaCommon_35, heptaCommon_0, heptaCommon_23, heptaCommon_38, heptaCommon_0, heptaCommon_38, heptaCommon_0, heptaCommon_23, heptaCommon_24, heptaCommon_23, heptaCommon_0, heptaCommon_0, heptaCommon_23, heptaCommon_0]
private theorem heptaCommonRow_25_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 25 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_25 j).Valid (heptaConsecutiveSets 25) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_26 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_29, heptaCommon_30, heptaCommon_31, heptaCommon_32, heptaCommon_29, heptaCommon_30, heptaCommon_38, heptaCommon_29, heptaCommon_31, heptaCommon_29, heptaCommon_0, heptaCommon_31, heptaCommon_38, heptaCommon_31, heptaCommon_0, heptaCommon_0, heptaCommon_38, heptaCommon_0, heptaCommon_38, heptaCommon_0, heptaCommon_0, heptaCommon_29, heptaCommon_30, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0]
private theorem heptaCommonRow_26_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 26 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_26 j).Valid (heptaConsecutiveSets 26) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_27 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_0, heptaCommon_30, heptaCommon_30, heptaCommon_32, heptaCommon_32, heptaCommon_30, heptaCommon_30, heptaCommon_0, heptaCommon_1, heptaCommon_0, heptaCommon_40, heptaCommon_3, heptaCommon_32, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_3, heptaCommon_0, heptaCommon_0, heptaCommon_0, heptaCommon_30, heptaCommon_30, heptaCommon_3, heptaCommon_0, heptaCommon_0, heptaCommon_3]
private theorem heptaCommonRow_27_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 27 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_27 j).Valid (heptaConsecutiveSets 27) (heptaConsecutiveSets j) := by
  decide +kernel

private def heptaCommonRow_28 : Fin 29 → HeptaCommonWitness :=
  ![heptaCommon_0, heptaCommon_23, heptaCommon_24, heptaCommon_23, heptaCommon_31, heptaCommon_32, heptaCommon_26, heptaCommon_26, heptaCommon_38, heptaCommon_24, heptaCommon_31, heptaCommon_29, heptaCommon_0, heptaCommon_31, heptaCommon_38, heptaCommon_31, heptaCommon_0, heptaCommon_23, heptaCommon_38, heptaCommon_0, heptaCommon_38, heptaCommon_0, heptaCommon_23, heptaCommon_24, heptaCommon_23, heptaCommon_0, heptaCommon_0, heptaCommon_23, heptaCommon_0]
private theorem heptaCommonRow_28_valid : ∀ j : Fin 29,
    HeptaConsecutiveSet (heptaConsecutiveSets 28 ∪ heptaConsecutiveSets j) ∨
      (heptaCommonRow_28 j).Valid (heptaConsecutiveSets 28) (heptaConsecutiveSets j) := by
  decide +kernel

/-- Opposite exclusive labels with a common-neighbor bag outside the union. -/
theorem hepta_common_witness (A B : Finset (Fin 7))
    (hA : HeptaConsecutiveSet A) (hB : HeptaConsecutiveSet B)
    (hU : ¬HeptaConsecutiveSet (A ∪ B)) :
    ∃ w : HeptaCommonWitness, w.Valid A B := by
  obtain ⟨i, rfl⟩ := heptaConsecutiveSets_complete A hA
  obtain ⟨j, rfl⟩ := heptaConsecutiveSets_complete B hB
  fin_cases i
  · exact ⟨heptaCommonRow_0 j, (heptaCommonRow_0_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_1 j, (heptaCommonRow_1_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_2 j, (heptaCommonRow_2_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_3 j, (heptaCommonRow_3_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_4 j, (heptaCommonRow_4_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_5 j, (heptaCommonRow_5_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_6 j, (heptaCommonRow_6_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_7 j, (heptaCommonRow_7_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_8 j, (heptaCommonRow_8_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_9 j, (heptaCommonRow_9_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_10 j, (heptaCommonRow_10_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_11 j, (heptaCommonRow_11_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_12 j, (heptaCommonRow_12_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_13 j, (heptaCommonRow_13_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_14 j, (heptaCommonRow_14_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_15 j, (heptaCommonRow_15_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_16 j, (heptaCommonRow_16_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_17 j, (heptaCommonRow_17_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_18 j, (heptaCommonRow_18_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_19 j, (heptaCommonRow_19_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_20 j, (heptaCommonRow_20_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_21 j, (heptaCommonRow_21_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_22 j, (heptaCommonRow_22_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_23 j, (heptaCommonRow_23_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_24 j, (heptaCommonRow_24_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_25 j, (heptaCommonRow_25_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_26 j, (heptaCommonRow_26_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_27 j, (heptaCommonRow_27_valid j).resolve_left hU⟩
  · exact ⟨heptaCommonRow_28 j, (heptaCommonRow_28_valid j).resolve_left hU⟩

end TwoP3
