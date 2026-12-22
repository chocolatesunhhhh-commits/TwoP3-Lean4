import TwoP3Formal.NoTailGeometry

/-!
# Finite geometry for the no-tail argument

These certificates concern only the seven bag indices. The connected-set
application proves statements for arbitrary induced paths in arbitrary graphs.
-/
namespace TwoP3
open SimpleGraph FullHeptagram
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A set of bag indices contained in three consecutive positions. -/
def HeptaConsecutiveSet (A : Finset (Fin 7)) : Prop :=
  ∃ t, ∀ i ∈ A, ThreeConsecutive t i

instance (A : Finset (Fin 7)) : Decidable (HeptaConsecutiveSet A) := by
  unfold HeptaConsecutiveSet
  infer_instance

/-- The label shape of a positive tail, with one optional distance-two bag. -/
def TailLabelShape (A B : Finset (Fin 7)) (t r : Fin 7) : Prop :=
  (r = t - 2 ∨ r = t + 2) ∧
  t - 3 ∈ A ∧ t - 3 ∉ B ∧ t + 3 ∈ A ∧ t + 3 ∉ B ∧
  t ∈ B ∧ t ∉ A ∧
  ∀ i ∈ A ∪ B, i = t - 3 ∨ i = t + 3 ∨ i = t ∨ i = r

instance (A B : Finset (Fin 7)) (t r : Fin 7) : Decidable (TailLabelShape A B t r) := by
  unfold TailLabelShape
  infer_instance

structure HeptaCommonWitness where
  a : Fin 7
  b : Fin 7
  c : Fin 7

def HeptaCommonWitness.Valid (A B : Finset (Fin 7)) (w : HeptaCommonWitness) : Prop :=
  w.a ∈ A ∧ w.a ∉ B ∧ w.b ∈ B ∧ w.b ∉ A ∧
  HeptaOpposite w.a w.b ∧ w.c ∉ A ∪ B ∧ HeptaNear w.a w.c ∧ HeptaNear w.b w.c

instance (A B : Finset (Fin 7)) (w : HeptaCommonWitness) : Decidable (w.Valid A B) := by
  unfold HeptaCommonWitness.Valid
  infer_instance

inductive HeptaEvenWitness where
  | edge (a b : Fin 7)
  | standard (r : Fin 7) (rev : Bool)
  | forcedPath (a b d e : Fin 7)
  | tail (t r : Fin 7) (rev : Bool)

def HeptaEvenWitness.Valid (A B : Finset (Fin 7)) (ex : Fin 7) : HeptaEvenWitness → Prop
  | .edge a b => a ∈ A ∧ a ∉ B ∧ b ∈ B ∧ b ∉ A ∧ ForcedComplete ex a b
  | .standard r rev =>
      (if rev then r + 2 else r - 2) ∈ A ∧ (if rev then r + 2 else r - 2) ∉ B ∧
      (if rev then r - 2 else r + 2) ∈ B ∧ (if rev then r - 2 else r + 2) ∉ A ∧
      r - 1 ∉ A ∪ B ∧ r + 1 ∉ A ∪ B
  | .forcedPath a b d e =>
      a ∈ A ∧ a ∉ B ∧ b ∈ B ∧ b ∉ A ∧ d ∉ A ∪ B ∧ e ∉ A ∪ B ∧
      ForcedComplete ex a d ∧ HeptaNear d e ∧ ForcedComplete ex e b ∧
      HeptaOpposite a e ∧ HeptaOpposite d b
  | .tail t r rev => if rev then TailLabelShape B A t r else TailLabelShape A B t r

instance (A B : Finset (Fin 7)) (ex : Fin 7) (w : HeptaEvenWitness) :
    Decidable (w.Valid A B ex) := by
  cases w <;> unfold HeptaEvenWitness.Valid <;> infer_instance

namespace NoTailIndexCertificate

def heptaConsecutiveSets : Fin 29 → Finset (Fin 7) :=
  ![∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {0, 1, 2}, {3}, {1, 3}, {2, 3}, {1, 2, 3}, {4}, {2, 4}, {3, 4}, {2, 3, 4}, {5}, {0, 5}, {3, 5}, {4, 5}, {3, 4, 5}, {6}, {0, 6}, {1, 6}, {0, 1, 6}, {4, 6}, {5, 6}, {0, 5, 6}, {4, 5, 6}]

theorem heptaConsecutiveSets_complete :
    ∀ s : Finset (Fin 7), HeptaConsecutiveSet s → ∃ i, s = heptaConsecutiveSets i := by
  decide +kernel

def heptaCommon_0 : HeptaCommonWitness := ⟨0, 3, 1⟩
def heptaCommon_1 : HeptaCommonWitness := ⟨0, 3, 2⟩
def heptaCommon_2 : HeptaCommonWitness := ⟨0, 3, 5⟩
def heptaCommon_3 : HeptaCommonWitness := ⟨0, 4, 2⟩
def heptaCommon_4 : HeptaCommonWitness := ⟨0, 4, 5⟩
def heptaCommon_5 : HeptaCommonWitness := ⟨1, 4, 2⟩
def heptaCommon_6 : HeptaCommonWitness := ⟨1, 4, 3⟩
def heptaCommon_7 : HeptaCommonWitness := ⟨1, 4, 6⟩
def heptaCommon_8 : HeptaCommonWitness := ⟨1, 5, 0⟩
def heptaCommon_9 : HeptaCommonWitness := ⟨1, 5, 3⟩
def heptaCommon_10 : HeptaCommonWitness := ⟨2, 5, 0⟩
def heptaCommon_11 : HeptaCommonWitness := ⟨2, 5, 3⟩
def heptaCommon_12 : HeptaCommonWitness := ⟨2, 6, 0⟩
def heptaCommon_13 : HeptaCommonWitness := ⟨2, 6, 1⟩
def heptaCommon_14 : HeptaCommonWitness := ⟨2, 6, 4⟩
def heptaCommon_15 : HeptaCommonWitness := ⟨0, 4, 6⟩
def heptaCommon_16 : HeptaCommonWitness := ⟨1, 5, 6⟩
def heptaCommon_17 : HeptaCommonWitness := ⟨3, 0, 1⟩
def heptaCommon_18 : HeptaCommonWitness := ⟨3, 0, 2⟩
def heptaCommon_19 : HeptaCommonWitness := ⟨3, 0, 5⟩
def heptaCommon_20 : HeptaCommonWitness := ⟨3, 6, 1⟩
def heptaCommon_21 : HeptaCommonWitness := ⟨3, 6, 4⟩
def heptaCommon_22 : HeptaCommonWitness := ⟨2, 5, 4⟩
def heptaCommon_23 : HeptaCommonWitness := ⟨4, 0, 2⟩
def heptaCommon_24 : HeptaCommonWitness := ⟨4, 1, 2⟩
def heptaCommon_25 : HeptaCommonWitness := ⟨4, 0, 5⟩
def heptaCommon_26 : HeptaCommonWitness := ⟨4, 1, 3⟩
def heptaCommon_27 : HeptaCommonWitness := ⟨4, 1, 6⟩
def heptaCommon_28 : HeptaCommonWitness := ⟨3, 6, 5⟩
def heptaCommon_29 : HeptaCommonWitness := ⟨5, 1, 0⟩
def heptaCommon_30 : HeptaCommonWitness := ⟨5, 1, 3⟩
def heptaCommon_31 : HeptaCommonWitness := ⟨5, 2, 0⟩
def heptaCommon_32 : HeptaCommonWitness := ⟨5, 2, 3⟩
def heptaCommon_33 : HeptaCommonWitness := ⟨5, 1, 6⟩
def heptaCommon_34 : HeptaCommonWitness := ⟨4, 0, 6⟩
def heptaCommon_35 : HeptaCommonWitness := ⟨6, 2, 0⟩
def heptaCommon_36 : HeptaCommonWitness := ⟨6, 2, 1⟩
def heptaCommon_37 : HeptaCommonWitness := ⟨6, 2, 4⟩
def heptaCommon_38 : HeptaCommonWitness := ⟨6, 3, 1⟩
def heptaCommon_39 : HeptaCommonWitness := ⟨6, 3, 4⟩
def heptaCommon_40 : HeptaCommonWitness := ⟨5, 2, 4⟩
def heptaEven_0 : HeptaEvenWitness := .standard 5 true
def heptaEven_1 : HeptaEvenWitness := .edge 0 1
def heptaEven_2 : HeptaEvenWitness := .edge 0 2
def heptaEven_3 : HeptaEvenWitness := .standard 2 false
def heptaEven_4 : HeptaEvenWitness := .tail 0 5 true
def heptaEven_5 : HeptaEvenWitness := .tail 0 2 true
def heptaEven_6 : HeptaEvenWitness := .edge 0 5
def heptaEven_7 : HeptaEvenWitness := .edge 0 6
def heptaEven_8 : HeptaEvenWitness := .standard 6 true
def heptaEven_9 : HeptaEvenWitness := .edge 1 2
def heptaEven_10 : HeptaEvenWitness := .edge 1 3
def heptaEven_11 : HeptaEvenWitness := .standard 3 false
def heptaEven_12 : HeptaEvenWitness := .edge 1 0
def heptaEven_13 : HeptaEvenWitness := .tail 1 6 true
def heptaEven_14 : HeptaEvenWitness := .tail 1 3 true
def heptaEven_15 : HeptaEvenWitness := .edge 1 6
def heptaEven_16 : HeptaEvenWitness := .tail 4 2 false
def heptaEven_17 : HeptaEvenWitness := .forcedPath 0 2 5 3
def heptaEven_18 : HeptaEvenWitness := .forcedPath 1 3 6 5
def heptaEven_19 : HeptaEvenWitness := .forcedPath 0 5 2 3
def heptaEven_20 : HeptaEvenWitness := .forcedPath 1 6 3 5
def heptaEven_21 : HeptaEvenWitness := .standard 0 true
def heptaEven_22 : HeptaEvenWitness := .edge 2 0
def heptaEven_23 : HeptaEvenWitness := .edge 2 3
def heptaEven_24 : HeptaEvenWitness := .edge 2 4
def heptaEven_25 : HeptaEvenWitness := .standard 4 false
def heptaEven_26 : HeptaEvenWitness := .edge 2 1
def heptaEven_27 : HeptaEvenWitness := .tail 2 0 true
def heptaEven_28 : HeptaEvenWitness := .tail 2 4 true
def heptaEven_29 : HeptaEvenWitness := .forcedPath 2 4 1 6
def heptaEven_30 : HeptaEvenWitness := .forcedPath 0 5 1 3
def heptaEven_31 : HeptaEvenWitness := .tail 5 3 false
def heptaEven_32 : HeptaEvenWitness := .forcedPath 2 0 4 6
def heptaEven_33 : HeptaEvenWitness := .forcedPath 1 3 6 4
def heptaEven_34 : HeptaEvenWitness := .forcedPath 2 4 0 6
def heptaEven_35 : HeptaEvenWitness := .forcedPath 1 6 3 4
def heptaEven_36 : HeptaEvenWitness := .tail 5 0 false
def heptaEven_37 : HeptaEvenWitness := .standard 5 false
def heptaEven_38 : HeptaEvenWitness := .edge 3 1
def heptaEven_39 : HeptaEvenWitness := .edge 3 2
def heptaEven_40 : HeptaEvenWitness := .edge 3 5
def heptaEven_41 : HeptaEvenWitness := .standard 1 true
def heptaEven_42 : HeptaEvenWitness := .tail 3 1 true
def heptaEven_43 : HeptaEvenWitness := .edge 3 4
def heptaEven_44 : HeptaEvenWitness := .tail 3 5 true
def heptaEven_45 : HeptaEvenWitness := .forcedPath 3 5 2 0
def heptaEven_46 : HeptaEvenWitness := .forcedPath 1 6 2 4
def heptaEven_47 : HeptaEvenWitness := .tail 6 4 false
def heptaEven_48 : HeptaEvenWitness := .forcedPath 2 0 4 5
def heptaEven_49 : HeptaEvenWitness := .forcedPath 3 1 5 0
def heptaEven_50 : HeptaEvenWitness := .forcedPath 2 4 0 5
def heptaEven_51 : HeptaEvenWitness := .forcedPath 3 5 1 0
def heptaEven_52 : HeptaEvenWitness := .tail 6 1 false
def heptaEven_53 : HeptaEvenWitness := .standard 2 true
def heptaEven_54 : HeptaEvenWitness := .standard 6 false
def heptaEven_55 : HeptaEvenWitness := .tail 4 2 true
def heptaEven_56 : HeptaEvenWitness := .edge 4 2
def heptaEven_57 : HeptaEvenWitness := .edge 4 3
def heptaEven_58 : HeptaEvenWitness := .edge 4 5
def heptaEven_59 : HeptaEvenWitness := .edge 4 6
def heptaEven_60 : HeptaEvenWitness := .tail 4 6 true
def heptaEven_61 : HeptaEvenWitness := .forcedPath 2 0 3 5
def heptaEven_62 : HeptaEvenWitness := .forcedPath 4 6 3 1
def heptaEven_63 : HeptaEvenWitness := .tail 0 5 false
def heptaEven_64 : HeptaEvenWitness := .forcedPath 3 1 5 6
def heptaEven_65 : HeptaEvenWitness := .forcedPath 4 2 6 1
def heptaEven_66 : HeptaEvenWitness := .forcedPath 3 5 1 6
def heptaEven_67 : HeptaEvenWitness := .forcedPath 4 6 2 1
def heptaEven_68 : HeptaEvenWitness := .tail 0 2 false
def heptaEven_69 : HeptaEvenWitness := .standard 3 true
def heptaEven_70 : HeptaEvenWitness := .edge 5 0
def heptaEven_71 : HeptaEvenWitness := .standard 0 false
def heptaEven_72 : HeptaEvenWitness := .tail 5 3 true
def heptaEven_73 : HeptaEvenWitness := .tail 5 0 true
def heptaEven_74 : HeptaEvenWitness := .edge 5 3
def heptaEven_75 : HeptaEvenWitness := .edge 5 4
def heptaEven_76 : HeptaEvenWitness := .edge 5 6
def heptaEven_77 : HeptaEvenWitness := .forcedPath 0 2 6 4
def heptaEven_78 : HeptaEvenWitness := .forcedPath 5 3 6 1
def heptaEven_79 : HeptaEvenWitness := .forcedPath 3 1 4 6
def heptaEven_80 : HeptaEvenWitness := .forcedPath 5 0 4 2
def heptaEven_81 : HeptaEvenWitness := .tail 1 6 false
def heptaEven_82 : HeptaEvenWitness := .forcedPath 5 0 3 2
def heptaEven_83 : HeptaEvenWitness := .forcedPath 4 2 6 0
def heptaEven_84 : HeptaEvenWitness := .forcedPath 5 3 0 2
def heptaEven_85 : HeptaEvenWitness := .forcedPath 4 6 2 0
def heptaEven_86 : HeptaEvenWitness := .tail 1 3 false
def heptaEven_87 : HeptaEvenWitness := .standard 4 true
def heptaEven_88 : HeptaEvenWitness := .edge 6 0
def heptaEven_89 : HeptaEvenWitness := .edge 6 1
def heptaEven_90 : HeptaEvenWitness := .standard 1 false
def heptaEven_91 : HeptaEvenWitness := .tail 6 4 true
def heptaEven_92 : HeptaEvenWitness := .tail 6 1 true
def heptaEven_93 : HeptaEvenWitness := .edge 6 4
def heptaEven_94 : HeptaEvenWitness := .edge 6 5
def heptaEven_95 : HeptaEvenWitness := .tail 3 1 false
def heptaEven_96 : HeptaEvenWitness := .forcedPath 6 1 4 2
def heptaEven_97 : HeptaEvenWitness := .forcedPath 0 2 5 4
def heptaEven_98 : HeptaEvenWitness := .forcedPath 6 4 1 2
def heptaEven_99 : HeptaEvenWitness := .forcedPath 0 5 2 4
def heptaEven_100 : HeptaEvenWitness := .forcedPath 1 3 0 5
def heptaEven_101 : HeptaEvenWitness := .forcedPath 6 4 0 2
def heptaEven_102 : HeptaEvenWitness := .tail 4 6 false
def heptaEven_103 : HeptaEvenWitness := .forcedPath 6 1 5 3
def heptaEven_104 : HeptaEvenWitness := .forcedPath 4 2 5 0
def heptaEven_105 : HeptaEvenWitness := .tail 2 0 false
def heptaEven_106 : HeptaEvenWitness := .forcedPath 5 0 3 1
def heptaEven_107 : HeptaEvenWitness := .forcedPath 6 1 4 3
def heptaEven_108 : HeptaEvenWitness := .forcedPath 5 3 0 1
def heptaEven_109 : HeptaEvenWitness := .forcedPath 6 4 1 3
def heptaEven_110 : HeptaEvenWitness := .tail 3 5 false
def heptaEven_111 : HeptaEvenWitness := .tail 2 4 false

end NoTailIndexCertificate
end TwoP3
