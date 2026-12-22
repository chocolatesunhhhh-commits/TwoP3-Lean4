import TwoP3Formal.Forbidden

/-!
# Certified classification of one-vertex extensions of `T11`

There are eleven independent adjacency choices. The finite certificate table
below supplies an actual induced five-cycle or an actual induced complement of
two three-vertex paths for every neighborhood outside the three stated classes.
The table is checked by the Lean kernel. Its later application to an arbitrary
number of vertices uses representative selection, not bounded graph enumeration.
-/
namespace TwoP3
open SimpleGraph

/-- An arbitrary one-vertex extension; `none` denotes the new vertex. -/
def T11Extension (p : Fin 11 → Bool) : SimpleGraph (Option (Fin 11)) where
  Adj
    | none, none => False
    | some i, none => p i = true
    | none, some j => p j = true
    | some i, some j => T11.Adj i j
  symm := by
    rintro (_ | i) (_ | j) h <;> first | exact h | exact T11.symm h
  loopless := by
    rintro (_ | i)
    · simp
    · exact T11.loopless i

instance (p : Fin 11 → Bool) : DecidableRel (T11Extension p).Adj := by
  rintro (_ | i) (_ | j) <;> dsimp [T11Extension] <;> infer_instance

/-- The three possible neighborhood shapes: universal, a false twin, or a clique. -/
def T11GoodPattern (p : Fin 11 → Bool) : Prop :=
  (∀ i, p i = true) ∨
  (∃ k, ∀ i, p i = true ↔ T11.Adj k i) ∨
  (∀ i j, p i = true → p j = true → i ≠ j → T11.Adj i j)

instance (p : Fin 11 → Bool) : Decidable (T11GoodPattern p) := by
  unfold T11GoodPattern
  infer_instance

private inductive T11Certificate
  | hole (f : Fin 5 → Option (Fin 11))
  | forbidden (f : Fin 3 ⊕ Fin 3 → Option (Fin 11))

private def T11Certificate.Valid (p : Fin 11 → Bool) : T11Certificate → Prop
  | .hole f => Function.Injective f ∧
      ∀ i j, (T11Extension p).Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j
  | .forbidden f => Function.Injective f ∧
      ∀ i j, (T11Extension p).Adj (f i) (f j) ↔ TwoP3.forbidden.Adj i j

private instance (p : Fin 11 → Bool) (c : T11Certificate) : Decidable (c.Valid p) := by
  cases c <;> dsimp [T11Certificate.Valid] <;> infer_instance

private def t11Certificate_c0 : T11Certificate := .hole ![some 0, some 3, some 9, some 1, none]

private def t11Certificate_c1 : T11Certificate := .hole ![some 0, some 3, some 9, some 2, none]

private def t11Certificate_c2 : T11Certificate := .hole ![some 1, some 4, some 10, some 2, none]

private def t11Certificate_c3 : T11Certificate := .hole ![some 1, some 4, some 0, some 3, none]

private def t11Certificate_c4 : T11Certificate := .hole ![some 1, some 4, some 10, some 3, none]

private def t11Certificate_c5 : T11Certificate := .hole ![some 2, some 5, some 0, some 3, none]

private def t11Certificate_c6 : T11Certificate := .hole ![some 0, some 4, some 9, some 2, none]

private def t11Certificate_c7 : T11Certificate := .hole ![some 2, some 5, some 0, some 4, none]

private def t11Certificate_c8 : T11Certificate := .hole ![some 3, some 6, some 1, some 4, none]

private def t11Certificate_c9 : T11Certificate := .hole ![some 1, some 5, some 0, some 3, none]

private def t11Certificate_c10 : T11Certificate := .hole ![some 1, some 5, some 10, some 3, none]

private def t11Certificate_c11 : T11Certificate := .hole ![some 2, some 5, some 1, some 4, none]

private def t11Certificate_c12 : T11Certificate := .hole ![some 3, some 6, some 1, some 5, none]

private def t11Certificate_c13 : T11Certificate := .hole ![some 4, some 7, some 2, some 5, none]

private def t11Certificate_c14 : T11Certificate := .hole ![some 2, some 6, some 0, some 4, none]

private def t11Certificate_c15 : T11Certificate := .hole ![some 3, some 6, some 2, some 5, none]

private def t11Certificate_c16 : T11Certificate := .hole ![some 2, some 6, some 1, some 4, none]

private def t11Certificate_c17 : T11Certificate := .forbidden (Sum.elim ![some 0, some 1, some 3] ![some 6, some 7, none])

private def t11Certificate_c18 : T11Certificate := .forbidden (Sum.elim ![some 0, some 2, some 3] ![some 6, some 7, none])

private def t11Certificate_c19 : T11Certificate := .hole ![some 4, some 7, some 2, some 6, none]

private def t11Certificate_c20 : T11Certificate := .forbidden (Sum.elim ![some 0, some 9, none] ![some 3, some 4, some 6])

private def t11Certificate_c21 : T11Certificate := .hole ![some 5, some 8, some 3, some 6, none]

private def t11Certificate_c22 : T11Certificate := .hole ![some 3, some 7, some 1, some 5, none]

private def t11Certificate_c23 : T11Certificate := .forbidden (Sum.elim ![some 0, some 9, none] ![some 3, some 5, some 6])

private def t11Certificate_c24 : T11Certificate := .hole ![some 4, some 7, some 3, some 6, none]

private def t11Certificate_c25 : T11Certificate := .hole ![some 3, some 7, some 2, some 5, none]

private def t11Certificate_c26 : T11Certificate := .forbidden (Sum.elim ![some 0, some 1, some 3] ![some 7, some 6, none])

private def t11Certificate_c27 : T11Certificate := .forbidden (Sum.elim ![some 0, some 2, some 3] ![some 7, some 6, none])

private def t11Certificate_c28 : T11Certificate := .forbidden (Sum.elim ![some 0, some 2, some 4] ![some 7, some 8, none])

private def t11Certificate_c29 : T11Certificate := .forbidden (Sum.elim ![some 1, some 2, some 4] ![some 7, some 8, none])

private def t11Certificate_c30 : T11Certificate := .forbidden (Sum.elim ![some 1, some 3, some 4] ![some 7, some 8, none])

private def t11Certificate_c31 : T11Certificate := .hole ![some 5, some 8, some 3, some 7, none]

private def t11Certificate_c32 : T11Certificate := .forbidden (Sum.elim ![some 0, some 10, none] ![some 3, some 5, some 7])

private def t11Certificate_c33 : T11Certificate := .forbidden (Sum.elim ![some 0, some 1, none] ![some 4, some 5, some 7])

private def t11Certificate_c34 : T11Certificate := .forbidden (Sum.elim ![some 1, some 0, none] ![some 4, some 5, some 7])

private def t11Certificate_c35 : T11Certificate := .forbidden (Sum.elim ![some 0, some 10, none] ![some 4, some 5, some 7])

private def t11Certificate_c36 : T11Certificate := .hole ![some 6, some 9, some 4, some 7, none]

private def t11Certificate_c37 : T11Certificate := .forbidden (Sum.elim ![some 0, some 1, some 3] ![some 6, some 8, none])

private def t11Certificate_c38 : T11Certificate := .forbidden (Sum.elim ![some 0, some 2, some 3] ![some 6, some 8, none])

private def t11Certificate_c39 : T11Certificate := .hole ![some 4, some 8, some 2, some 6, none]

private def t11Certificate_c40 : T11Certificate := .forbidden (Sum.elim ![some 0, some 1, none] ![some 4, some 6, some 7])

private def t11Certificate_c41 : T11Certificate := .forbidden (Sum.elim ![some 1, some 0, none] ![some 4, some 6, some 7])

private def t11Certificate_c42 : T11Certificate := .forbidden (Sum.elim ![some 0, some 10, none] ![some 4, some 6, some 7])

private def t11Certificate_c43 : T11Certificate := .hole ![some 5, some 8, some 4, some 7, none]

private def t11Certificate_c44 : T11Certificate := .hole ![some 4, some 8, some 3, some 6, none]

private def t11Certificate_c45 : T11Certificate := .forbidden (Sum.elim ![some 0, some 1, some 3] ![some 8, some 6, none])

private def t11Certificate_c46 : T11Certificate := .forbidden (Sum.elim ![some 0, some 2, some 3] ![some 8, some 6, none])

private def t11Certificate_c47 : T11Certificate := .forbidden (Sum.elim ![some 0, some 2, some 4] ![some 8, some 7, none])

private def t11Certificate_c48 : T11Certificate := .forbidden (Sum.elim ![some 1, some 2, some 4] ![some 8, some 7, none])

private def t11Certificate_c49 : T11Certificate := .forbidden (Sum.elim ![some 1, some 3, some 4] ![some 8, some 7, none])

private def t11Certificate_c50 : T11Certificate := .forbidden (Sum.elim ![some 1, some 3, some 5] ![some 8, some 9, none])

private def t11Certificate_c51 : T11Certificate := .forbidden (Sum.elim ![some 2, some 3, some 5] ![some 8, some 9, none])

private def t11Certificate_c52 : T11Certificate := .forbidden (Sum.elim ![some 2, some 4, some 5] ![some 8, some 9, none])

private def t11Certificate_c53 : T11Certificate := .hole ![some 6, some 9, some 4, some 8, none]

private def t11Certificate_c54 : T11Certificate := .forbidden (Sum.elim ![some 0, some 1, none] ![some 4, some 6, some 8])

private def t11Certificate_c55 : T11Certificate := .forbidden (Sum.elim ![some 1, some 0, none] ![some 4, some 6, some 8])

private def t11Certificate_c56 : T11Certificate := .forbidden (Sum.elim ![some 0, some 1, none] ![some 5, some 6, some 8])

private def t11Certificate_c57 : T11Certificate := .forbidden (Sum.elim ![some 1, some 0, none] ![some 5, some 6, some 8])

private def t11Certificate_c58 : T11Certificate := .forbidden (Sum.elim ![some 0, some 2, none] ![some 5, some 6, some 8])

private def t11Certificate_c59 : T11Certificate := .forbidden (Sum.elim ![some 2, some 0, none] ![some 5, some 6, some 8])

private def t11Certificate_c60 : T11Certificate := .hole ![some 7, some 10, some 5, some 8, none]

private def t11Certificate_c61 : T11Certificate := .forbidden (Sum.elim ![some 1, some 2, some 4] ![some 7, some 9, none])

private def t11Certificate_c62 : T11Certificate := .forbidden (Sum.elim ![some 1, some 3, some 4] ![some 7, some 9, none])

private def t11Certificate_c63 : T11Certificate := .hole ![some 5, some 9, some 3, some 7, none]

private def t11Certificate_c64 : T11Certificate := .forbidden (Sum.elim ![some 0, some 1, none] ![some 5, some 7, some 8])

private def t11Certificate_c65 : T11Certificate := .forbidden (Sum.elim ![some 1, some 0, none] ![some 5, some 7, some 8])

private def t11Certificate_c66 : T11Certificate := .forbidden (Sum.elim ![some 0, some 2, none] ![some 5, some 7, some 8])

private def t11Certificate_c67 : T11Certificate := .forbidden (Sum.elim ![some 2, some 0, none] ![some 5, some 7, some 8])

private def t11Certificate_c68 : T11Certificate := .hole ![some 6, some 9, some 5, some 8, none]

private def t11Certificate_c69 : T11Certificate := .hole ![some 5, some 9, some 4, some 7, none]

private def t11Certificate_c70 : T11Certificate := .hole ![some 0, some 7, some 1, some 9, none]

private def t11Certificate_c71 : T11Certificate := .hole ![some 0, some 7, some 2, some 9, none]

private def t11Certificate_c72 : T11Certificate := .hole ![some 0, some 3, some 10, some 2, none]

private def t11Certificate_c73 : T11Certificate := .hole ![some 0, some 4, some 10, some 2, none]

private def t11Certificate_c74 : T11Certificate := .forbidden (Sum.elim ![some 1, some 0, some 9] ![some 4, some 5, none])

private def t11Certificate_c75 : T11Certificate := .forbidden (Sum.elim ![some 1, some 2, some 4] ![some 9, some 7, none])

private def t11Certificate_c76 : T11Certificate := .forbidden (Sum.elim ![some 1, some 3, some 4] ![some 9, some 7, none])

private def t11Certificate_c77 : T11Certificate := .forbidden (Sum.elim ![some 1, some 0, some 9] ![some 5, some 4, none])

private def t11Certificate_c78 : T11Certificate := .forbidden (Sum.elim ![some 2, some 0, some 9] ![some 5, some 6, none])

private def t11Certificate_c79 : T11Certificate := .forbidden (Sum.elim ![some 1, some 3, some 5] ![some 9, some 8, none])

private def t11Certificate_c80 : T11Certificate := .forbidden (Sum.elim ![some 2, some 3, some 5] ![some 9, some 8, none])

private def t11Certificate_c81 : T11Certificate := .forbidden (Sum.elim ![some 1, some 0, some 9] ![some 4, some 6, none])

private def t11Certificate_c82 : T11Certificate := .forbidden (Sum.elim ![some 2, some 4, some 5] ![some 9, some 8, none])

private def t11Certificate_c83 : T11Certificate := .forbidden (Sum.elim ![some 1, some 0, some 9] ![some 6, some 4, none])

private def t11Certificate_c84 : T11Certificate := .forbidden (Sum.elim ![some 2, some 0, some 9] ![some 6, some 5, none])

private def t11Certificate_c85 : T11Certificate := .forbidden (Sum.elim ![some 2, some 4, some 6] ![some 9, some 10, none])

private def t11Certificate_c86 : T11Certificate := .forbidden (Sum.elim ![some 3, some 4, some 6] ![some 9, some 0, none])

private def t11Certificate_c87 : T11Certificate := .forbidden (Sum.elim ![some 0, some 10, none] ![some 3, some 4, some 6])

private def t11Certificate_c88 : T11Certificate := .forbidden (Sum.elim ![some 3, some 5, some 6] ![some 9, some 0, none])

private def t11Certificate_c89 : T11Certificate := .forbidden (Sum.elim ![some 0, some 10, none] ![some 3, some 5, some 6])

private def t11Certificate_c90 : T11Certificate := .hole ![some 7, some 0, some 5, some 9, none]

private def t11Certificate_c91 : T11Certificate := .hole ![some 0, some 8, some 1, some 9, none]

private def t11Certificate_c92 : T11Certificate := .hole ![some 0, some 8, some 2, some 9, none]

private def t11Certificate_c93 : T11Certificate := .forbidden (Sum.elim ![some 0, some 9, some 7] ![some 3, some 4, none])

private def t11Certificate_c94 : T11Certificate := .forbidden (Sum.elim ![some 0, some 9, some 7] ![some 4, some 3, none])

private def t11Certificate_c95 : T11Certificate := .hole ![some 7, some 0, some 6, some 9, none]

private def t11Certificate_c96 : T11Certificate := .forbidden (Sum.elim ![some 1, some 2, none] ![some 5, some 7, some 9])

private def t11Certificate_c97 : T11Certificate := .forbidden (Sum.elim ![some 2, some 1, none] ![some 5, some 7, some 9])

private def t11Certificate_c98 : T11Certificate := .forbidden (Sum.elim ![some 1, some 2, none] ![some 6, some 7, some 9])

private def t11Certificate_c99 : T11Certificate := .forbidden (Sum.elim ![some 2, some 1, none] ![some 6, some 7, some 9])

private def t11Certificate_c100 : T11Certificate := .forbidden (Sum.elim ![some 1, some 3, none] ![some 6, some 7, some 9])

private def t11Certificate_c101 : T11Certificate := .forbidden (Sum.elim ![some 3, some 1, none] ![some 6, some 7, some 9])

private def t11Certificate_c102 : T11Certificate := .hole ![some 8, some 0, some 6, some 9, none]

private def t11Certificate_c103 : T11Certificate := .forbidden (Sum.elim ![some 0, some 9, some 8] ![some 3, some 4, none])

private def t11Certificate_c104 : T11Certificate := .forbidden (Sum.elim ![some 0, some 9, some 8] ![some 4, some 3, none])

private def t11Certificate_c105 : T11Certificate := .forbidden (Sum.elim ![some 0, some 9, some 8] ![some 3, some 5, none])

private def t11Certificate_c106 : T11Certificate := .forbidden (Sum.elim ![some 0, some 9, some 8] ![some 5, some 3, none])

private def t11Certificate_c107 : T11Certificate := .forbidden (Sum.elim ![some 2, some 3, some 5] ![some 8, some 10, none])

private def t11Certificate_c108 : T11Certificate := .forbidden (Sum.elim ![some 2, some 4, some 5] ![some 8, some 10, none])

private def t11Certificate_c109 : T11Certificate := .hole ![some 6, some 10, some 4, some 8, none]

private def t11Certificate_c110 : T11Certificate := .forbidden (Sum.elim ![some 1, some 2, none] ![some 6, some 8, some 9])

private def t11Certificate_c111 : T11Certificate := .forbidden (Sum.elim ![some 2, some 1, none] ![some 6, some 8, some 9])

private def t11Certificate_c112 : T11Certificate := .forbidden (Sum.elim ![some 1, some 3, none] ![some 6, some 8, some 9])

private def t11Certificate_c113 : T11Certificate := .forbidden (Sum.elim ![some 3, some 1, none] ![some 6, some 8, some 9])

private def t11Certificate_c114 : T11Certificate := .hole ![some 0, some 8, some 2, some 10, none]

private def t11Certificate_c115 : T11Certificate := .hole ![some 1, some 8, some 2, some 10, none]

private def t11Certificate_c116 : T11Certificate := .hole ![some 1, some 8, some 3, some 10, none]

private def t11Certificate_c117 : T11Certificate := .forbidden (Sum.elim ![some 2, some 0, some 10] ![some 5, some 6, none])

private def t11Certificate_c118 : T11Certificate := .forbidden (Sum.elim ![some 2, some 1, some 10] ![some 5, some 6, none])

private def t11Certificate_c119 : T11Certificate := .forbidden (Sum.elim ![some 2, some 3, some 5] ![some 10, some 8, none])

private def t11Certificate_c120 : T11Certificate := .forbidden (Sum.elim ![some 2, some 4, some 5] ![some 10, some 8, none])

private def t11Certificate_c121 : T11Certificate := .forbidden (Sum.elim ![some 2, some 0, some 10] ![some 6, some 5, none])

private def t11Certificate_c122 : T11Certificate := .forbidden (Sum.elim ![some 2, some 1, some 10] ![some 6, some 5, none])

private def t11Certificate_c123 : T11Certificate := .forbidden (Sum.elim ![some 3, some 1, some 10] ![some 6, some 7, none])

private def t11Certificate_c124 : T11Certificate := .forbidden (Sum.elim ![some 2, some 4, some 6] ![some 10, some 9, none])

private def t11Certificate_c125 : T11Certificate := .forbidden (Sum.elim ![some 3, some 4, some 6] ![some 10, some 0, none])

private def t11Certificate_c126 : T11Certificate := .forbidden (Sum.elim ![some 2, some 0, some 10] ![some 5, some 7, none])

private def t11Certificate_c127 : T11Certificate := .forbidden (Sum.elim ![some 2, some 1, some 10] ![some 5, some 7, none])

private def t11Certificate_c128 : T11Certificate := .forbidden (Sum.elim ![some 3, some 5, some 6] ![some 10, some 0, none])

private def t11Certificate_c129 : T11Certificate := .forbidden (Sum.elim ![some 2, some 0, some 10] ![some 7, some 5, none])

private def t11Certificate_c130 : T11Certificate := .forbidden (Sum.elim ![some 2, some 1, some 10] ![some 7, some 5, none])

private def t11Certificate_c131 : T11Certificate := .forbidden (Sum.elim ![some 3, some 1, some 10] ![some 7, some 6, none])

private def t11Certificate_c132 : T11Certificate := .forbidden (Sum.elim ![some 3, some 5, some 7] ![some 10, some 0, none])

private def t11Certificate_c133 : T11Certificate := .forbidden (Sum.elim ![some 4, some 5, some 7] ![some 10, some 0, none])

private def t11Certificate_c134 : T11Certificate := .forbidden (Sum.elim ![some 4, some 6, some 7] ![some 10, some 0, none])

private def t11Certificate_c135 : T11Certificate := .hole ![some 8, some 0, some 6, some 10, none]

private def t11Certificate_c136 : T11Certificate := .hole ![some 8, some 1, some 6, some 10, none]

private def t11Certificate_c137 : T11Certificate := .forbidden (Sum.elim ![some 0, some 10, some 8] ![some 3, some 4, none])

private def t11Certificate_c138 : T11Certificate := .forbidden (Sum.elim ![some 0, some 10, some 8] ![some 4, some 3, none])

private def t11Certificate_c139 : T11Certificate := .forbidden (Sum.elim ![some 1, some 10, some 8] ![some 4, some 5, none])

private def t11Certificate_c140 : T11Certificate := .forbidden (Sum.elim ![some 0, some 10, some 8] ![some 3, some 5, none])

private def t11Certificate_c141 : T11Certificate := .forbidden (Sum.elim ![some 0, some 10, some 8] ![some 5, some 3, none])

private def t11Certificate_c142 : T11Certificate := .forbidden (Sum.elim ![some 1, some 10, some 8] ![some 5, some 4, none])

private def t11Certificate_c143 : T11Certificate := .hole ![some 8, some 0, some 7, some 10, none]

private def t11Certificate_c144 : T11Certificate := .hole ![some 8, some 1, some 7, some 10, none]

private def t11Certificate_c145 : T11Certificate := .forbidden (Sum.elim ![some 2, some 3, none] ![some 6, some 8, some 10])

private def t11Certificate_c146 : T11Certificate := .forbidden (Sum.elim ![some 3, some 2, none] ![some 6, some 8, some 10])

private def t11Certificate_c147 : T11Certificate := .forbidden (Sum.elim ![some 2, some 3, none] ![some 7, some 8, some 10])

private def t11Certificate_c148 : T11Certificate := .forbidden (Sum.elim ![some 3, some 2, none] ![some 7, some 8, some 10])

private def t11Certificate_c149 : T11Certificate := .forbidden (Sum.elim ![some 2, some 4, none] ![some 7, some 8, some 10])

private def t11Certificate_c150 : T11Certificate := .forbidden (Sum.elim ![some 4, some 2, none] ![some 7, some 8, some 10])

private def t11Certificate_c151 : T11Certificate := .hole ![some 1, some 9, some 2, some 10, none]

private def t11Certificate_c152 : T11Certificate := .hole ![some 9, some 1, some 7, some 10, none]

private def t11Certificate_c153 : T11Certificate := .forbidden (Sum.elim ![some 1, some 10, some 9] ![some 4, some 5, none])

private def t11Certificate_c154 : T11Certificate := .forbidden (Sum.elim ![some 1, some 10, some 9] ![some 5, some 4, none])

private def t11Certificate_c155 : T11Certificate := .forbidden (Sum.elim ![some 1, some 10, some 9] ![some 4, some 6, none])

private def t11Certificate_c156 : T11Certificate := .forbidden (Sum.elim ![some 1, some 10, some 9] ![some 6, some 4, none])

private def t11Certificate_c157 : T11Certificate := .forbidden (Sum.elim ![some 2, some 3, none] ![some 7, some 9, some 10])

private def t11Certificate_c158 : T11Certificate := .forbidden (Sum.elim ![some 3, some 2, none] ![some 7, some 9, some 10])

private def t11Certificate_c159 : T11Certificate := .forbidden (Sum.elim ![some 2, some 4, none] ![some 7, some 9, some 10])

private def t11Certificate_c160 : T11Certificate := .forbidden (Sum.elim ![some 4, some 2, none] ![some 7, some 9, some 10])

private def t11Decision_0 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c0 else t11Certificate_c87

private def t11Decision_1 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_0 p) else t11Certificate_c58

private def t11Decision_2 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_1 p) else t11Certificate_c74

private def t11Decision_3 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c77 else t11Certificate_c83

private def t11Decision_4 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_2 p) else (t11Decision_3 p)

private def t11Decision_5 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c121 else t11Certificate_c20

private def t11Decision_6 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c20 else (t11Decision_5 p)

private def t11Decision_7 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c137 else t11Certificate_c23

private def t11Decision_8 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c121 else t11Certificate_c6

private def t11Decision_9 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_7 p) else (t11Decision_8 p)

private def t11Decision_10 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_6 p) else (t11Decision_9 p)

private def t11Decision_11 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c137 else t11Certificate_c4

private def t11Decision_12 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c20 else (t11Decision_11 p)

private def t11Decision_13 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c58 else (t11Decision_12 p)

private def t11Decision_14 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_10 p) else (t11Decision_13 p)

private def t11Decision_15 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_4 p) else (t11Decision_14 p)

private def t11Decision_16 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_15 p) else t11Certificate_c37

private def t11Decision_17 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_16 p) else t11Certificate_c17

private def t11Decision_18 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c81 else t11Certificate_c74

private def t11Decision_19 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c0 else t11Certificate_c73

private def t11Decision_20 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_19 p) else t11Certificate_c71

private def t11Decision_21 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c77 else (t11Decision_20 p)

private def t11Decision_22 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_18 p) else (t11Decision_21 p)

private def t11Decision_23 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c117 else t11Certificate_c0

private def t11Decision_24 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c0 else t11Certificate_c10

private def t11Decision_25 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_23 p) else (t11Decision_24 p)

private def t11Decision_26 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c117 else t11Certificate_c6

private def t11Decision_27 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_26 p) else t11Certificate_c6

private def t11Decision_28 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_25 p) else (t11Decision_27 p)

private def t11Decision_29 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c15 else t11Certificate_c10

private def t11Decision_30 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_29 p) else t11Certificate_c4

private def t11Decision_31 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c114 else (t11Decision_30 p)

private def t11Decision_32 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_28 p) else (t11Decision_31 p)

private def t11Decision_33 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_22 p) else (t11Decision_32 p)

private def t11Decision_34 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c45 else (t11Decision_33 p)

private def t11Decision_35 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c26 else (t11Decision_34 p)

private def t11Decision_36 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_17 p) else (t11Decision_35 p)

private def t11Decision_37 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c94 else t11Certificate_c28

private def t11Decision_38 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c126 else t11Certificate_c75

private def t11Decision_39 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c47 else (t11Decision_38 p)

private def t11Decision_40 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_37 p) else (t11Decision_39 p)

private def t11Decision_41 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c94 else t11Certificate_c71

private def t11Decision_42 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c58 else (t11Decision_41 p)

private def t11Decision_43 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_40 p) else (t11Decision_42 p)

private def t11Decision_44 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_43 p) else t11Certificate_c81

private def t11Decision_45 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_44 p) else t11Certificate_c77

private def t11Decision_46 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c138 else t11Certificate_c117

private def t11Decision_47 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_46 p) else t11Certificate_c35

private def t11Decision_48 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_47 p) else t11Certificate_c28

private def t11Decision_49 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c141 else t11Certificate_c0

private def t11Decision_50 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_49 p) else t11Certificate_c0

private def t11Decision_51 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_50 p) else (t11Decision_23 p)

private def t11Decision_52 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_48 p) else (t11Decision_51 p)

private def t11Decision_53 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c47 else t11Certificate_c126

private def t11Decision_54 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_53 p) else t11Certificate_c126

private def t11Decision_55 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c47 else t11Certificate_c117

private def t11Decision_56 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_55 p) else t11Certificate_c117

private def t11Decision_57 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_54 p) else (t11Decision_56 p)

private def t11Decision_58 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c47 else t11Certificate_c0

private def t11Decision_59 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_58 p) else t11Certificate_c0

private def t11Decision_60 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_57 p) else (t11Decision_59 p)

private def t11Decision_61 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_52 p) else (t11Decision_60 p)

private def t11Decision_62 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c138 else t11Certificate_c141

private def t11Decision_63 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_62 p) else t11Certificate_c0

private def t11Decision_64 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c66 else (t11Decision_63 p)

private def t11Decision_65 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c58 else (t11Decision_64 p)

private def t11Decision_66 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c0 else t11Certificate_c35

private def t11Decision_67 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_66 p) else t11Certificate_c0

private def t11Decision_68 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_67 p) else t11Certificate_c0

private def t11Decision_69 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_65 p) else (t11Decision_68 p)

private def t11Decision_70 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_61 p) else (t11Decision_69 p)

private def t11Decision_71 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_45 p) else (t11Decision_70 p)

private def t11Decision_72 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c0 else t11Certificate_c116

private def t11Decision_73 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c129 else (t11Decision_72 p)

private def t11Decision_74 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_73 p) else t11Certificate_c72

private def t11Decision_75 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c0 else t11Certificate_c60

private def t11Decision_76 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_75 p) else t11Certificate_c92

private def t11Decision_77 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_76 p) else t11Certificate_c71

private def t11Decision_78 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_74 p) else (t11Decision_77 p)

private def t11Decision_79 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c83 else (t11Decision_78 p)

private def t11Decision_80 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c74 else (t11Decision_79 p)

private def t11Decision_81 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c121 else t11Certificate_c28

private def t11Decision_82 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_81 p) else t11Certificate_c121

private def t11Decision_83 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c129 else t11Certificate_c28

private def t11Decision_84 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_83 p) else t11Certificate_c129

private def t11Decision_85 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_82 p) else (t11Decision_84 p)

private def t11Decision_86 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c42 else t11Certificate_c61

private def t11Decision_87 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_86 p) else t11Certificate_c28

private def t11Decision_88 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_87 p) else t11Certificate_c0

private def t11Decision_89 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_85 p) else (t11Decision_88 p)

private def t11Decision_90 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c121 else t11Certificate_c0

private def t11Decision_91 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_90 p) else t11Certificate_c0

private def t11Decision_92 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c47 else (t11Decision_91 p)

private def t11Decision_93 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_92 p) else (t11Decision_91 p)

private def t11Decision_94 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_89 p) else (t11Decision_93 p)

private def t11Decision_95 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c138 else t11Certificate_c0

private def t11Decision_96 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c42 else t11Certificate_c0

private def t11Decision_97 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_96 p) else t11Certificate_c0

private def t11Decision_98 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_95 p) else (t11Decision_97 p)

private def t11Decision_99 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_98 p) else t11Certificate_c0

private def t11Decision_100 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_94 p) else (t11Decision_99 p)

private def t11Decision_101 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_80 p) else (t11Decision_100 p)

private def t11Decision_102 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_71 p) else (t11Decision_101 p)

private def t11Decision_103 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_36 p) else (t11Decision_102 p)

private def t11Decision_104 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c33 else t11Certificate_c54

private def t11Decision_105 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_104 p) else t11Certificate_c56

private def t11Decision_106 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c33 else t11Certificate_c38

private def t11Decision_107 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_106 p) else t11Certificate_c18

private def t11Decision_108 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c97 else t11Certificate_c1

private def t11Decision_109 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c33 else (t11Decision_108 p)

private def t11Decision_110 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c82 else t11Certificate_c70

private def t11Decision_111 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_110 p) else t11Certificate_c1

private def t11Decision_112 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c126 else (t11Decision_111 p)

private def t11Decision_113 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_109 p) else (t11Decision_112 p)

private def t11Decision_114 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_107 p) else (t11Decision_113 p)

private def t11Decision_115 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_105 p) else (t11Decision_114 p)

private def t11Decision_116 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c84 else t11Certificate_c38

private def t11Decision_117 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_116 p) else t11Certificate_c84

private def t11Decision_118 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_8 p) else t11Certificate_c38

private def t11Decision_119 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c121 else t11Certificate_c1

private def t11Decision_120 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_118 p) else (t11Decision_119 p)

private def t11Decision_121 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_117 p) else (t11Decision_120 p)

private def t11Decision_122 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c40 else (t11Decision_121 p)

private def t11Decision_123 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c54 else t11Certificate_c18

private def t11Decision_124 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_123 p) else t11Certificate_c18

private def t11Decision_125 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c54 else t11Certificate_c84

private def t11Decision_126 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_125 p) else t11Certificate_c84

private def t11Decision_127 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c54 else t11Certificate_c121

private def t11Decision_128 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_127 p) else t11Certificate_c121

private def t11Decision_129 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c54 else t11Certificate_c1

private def t11Decision_130 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_129 p) else t11Certificate_c1

private def t11Decision_131 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_128 p) else (t11Decision_130 p)

private def t11Decision_132 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_126 p) else (t11Decision_131 p)

private def t11Decision_133 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_124 p) else (t11Decision_132 p)

private def t11Decision_134 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_122 p) else (t11Decision_133 p)

private def t11Decision_135 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_115 p) else (t11Decision_134 p)

private def t11Decision_136 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c33 else t11Certificate_c27

private def t11Decision_137 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c64 else t11Certificate_c27

private def t11Decision_138 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_137 p) else t11Certificate_c27

private def t11Decision_139 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_136 p) else (t11Decision_138 p)

private def t11Decision_140 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c117 else t11Certificate_c1

private def t11Decision_141 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c78 else (t11Decision_140 p)

private def t11Decision_142 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c64 else (t11Decision_141 p)

private def t11Decision_143 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c33 else (t11Decision_142 p)

private def t11Decision_144 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c94 else t11Certificate_c1

private def t11Decision_145 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_144 p) else t11Certificate_c28

private def t11Decision_146 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c72 else t11Certificate_c91

private def t11Decision_147 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_146 p) else t11Certificate_c1

private def t11Decision_148 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_145 p) else (t11Decision_147 p)

private def t11Decision_149 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_84 p) else (t11Decision_148 p)

private def t11Decision_150 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_143 p) else (t11Decision_149 p)

private def t11Decision_151 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_139 p) else (t11Decision_150 p)

private def t11Decision_152 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c78 else t11Certificate_c70

private def t11Decision_153 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c46 else (t11Decision_152 p)

private def t11Decision_154 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c47 else t11Certificate_c78

private def t11Decision_155 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_154 p) else t11Certificate_c78

private def t11Decision_156 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c47 else t11Certificate_c70

private def t11Decision_157 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_156 p) else t11Certificate_c70

private def t11Decision_158 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_155 p) else (t11Decision_157 p)

private def t11Decision_159 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_153 p) else (t11Decision_158 p)

private def t11Decision_160 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c117 else t11Certificate_c16

private def t11Decision_161 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_160 p) else t11Certificate_c11

private def t11Decision_162 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_161 p) else (t11Decision_27 p)

private def t11Decision_163 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c46 else (t11Decision_162 p)

private def t11Decision_164 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_140 p) else t11Certificate_c1

private def t11Decision_165 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c47 else (t11Decision_164 p)

private def t11Decision_166 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_165 p) else (t11Decision_164 p)

private def t11Decision_167 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_163 p) else (t11Decision_166 p)

private def t11Decision_168 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_159 p) else (t11Decision_167 p)

private def t11Decision_169 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_151 p) else (t11Decision_168 p)

private def t11Decision_170 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_135 p) else (t11Decision_169 p)

private def t11Decision_171 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c158 else t11Certificate_c91

private def t11Decision_172 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c105 else (t11Decision_171 p)

private def t11Decision_173 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_172 p) else t11Certificate_c94

private def t11Decision_174 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c40 else (t11Decision_173 p)

private def t11Decision_175 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c33 else (t11Decision_174 p)

private def t11Decision_176 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c70 else t11Certificate_c87

private def t11Decision_177 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_176 p) else t11Certificate_c70

private def t11Decision_178 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c54 else (t11Decision_177 p)

private def t11Decision_179 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c105 else t11Certificate_c70

private def t11Decision_180 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c70 else (t11Decision_179 p)

private def t11Decision_181 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c104 else t11Certificate_c70

private def t11Decision_182 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_180 p) else (t11Decision_181 p)

private def t11Decision_183 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_178 p) else (t11Decision_182 p)

private def t11Decision_184 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_175 p) else (t11Decision_183 p)

private def t11Decision_185 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c33 else t11Certificate_c40

private def t11Decision_186 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then t11Certificate_c13 else t11Certificate_c19

private def t11Decision_187 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c114 else (t11Decision_186 p)

private def t11Decision_188 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then t11Certificate_c20 else (t11Decision_187 p)

private def t11Decision_189 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c54 else (t11Decision_188 p)

private def t11Decision_190 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_185 p) else (t11Decision_189 p)

private def t11Decision_191 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c114 else t11Certificate_c8

private def t11Decision_192 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c8 else (t11Decision_191 p)

private def t11Decision_193 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c33 else (t11Decision_192 p)

private def t11Decision_194 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c140 else t11Certificate_c114

private def t11Decision_195 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_194 p) else t11Certificate_c8

private def t11Decision_196 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_193 p) else (t11Decision_195 p)

private def t11Decision_197 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c33 else t11Certificate_c138

private def t11Decision_198 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_197 p) else t11Certificate_c138

private def t11Decision_199 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c33 else t11Certificate_c114

private def t11Decision_200 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_199 p) else t11Certificate_c114

private def t11Decision_201 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_198 p) else (t11Decision_200 p)

private def t11Decision_202 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c33 else t11Certificate_c13

private def t11Decision_203 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c60 else t11Certificate_c0

private def t11Decision_204 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_203 p) else t11Certificate_c0

private def t11Decision_205 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_202 p) else (t11Decision_204 p)

private def t11Decision_206 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_201 p) else (t11Decision_205 p)

private def t11Decision_207 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_196 p) else (t11Decision_206 p)

private def t11Decision_208 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_190 p) else (t11Decision_207 p)

private def t11Decision_209 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_184 p) else (t11Decision_208 p)

private def t11Decision_210 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c137 else t11Certificate_c12

private def t11Decision_211 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c103 else (t11Decision_210 p)

private def t11Decision_212 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c106 else (t11Decision_49 p)

private def t11Decision_213 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_211 p) else (t11Decision_212 p)

private def t11Decision_214 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c64 else (t11Decision_213 p)

private def t11Decision_215 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c56 else (t11Decision_214 p)

private def t11Decision_216 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c36 else t11Certificate_c60

private def t11Decision_217 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c137 else (t11Decision_216 p)

private def t11Decision_218 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c93 else (t11Decision_217 p)

private def t11Decision_219 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c0 else t11Certificate_c109

private def t11Decision_220 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_219 p) else t11Certificate_c36

private def t11Decision_221 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c136 else t11Certificate_c60

private def t11Decision_222 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_220 p) else (t11Decision_221 p)

private def t11Decision_223 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_218 p) else (t11Decision_222 p)

private def t11Decision_224 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then t11Certificate_c103 else t11Certificate_c70

private def t11Decision_225 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c144 else t11Certificate_c136

private def t11Decision_226 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then t11Certificate_c137 else (t11Decision_225 p)

private def t11Decision_227 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c53 else t11Certificate_c0

private def t11Decision_228 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_226 p) else (t11Decision_227 p)

private def t11Decision_229 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_224 p) else (t11Decision_228 p)

private def t11Decision_230 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_223 p) else (t11Decision_229 p)

private def t11Decision_231 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_215 p) else (t11Decision_230 p)

private def t11Decision_232 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then t11Certificate_c93 else t11Certificate_c91

private def t11Decision_233 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c70 else t11Certificate_c89

private def t11Decision_234 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_233 p) else t11Certificate_c70

private def t11Decision_235 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_234 p) else t11Certificate_c70

private def t11Decision_236 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_235 p) else t11Certificate_c70

private def t11Decision_237 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_232 p) else (t11Decision_236 p)

private def t11Decision_238 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c23 else t11Certificate_c114

private def t11Decision_239 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_238 p) else t11Certificate_c114

private def t11Decision_240 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_239 p) else t11Certificate_c114

private def t11Decision_241 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c32 else t11Certificate_c12

private def t11Decision_242 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c23 else (t11Decision_241 p)

private def t11Decision_243 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c31 else t11Certificate_c0

private def t11Decision_244 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c21 else (t11Decision_243 p)

private def t11Decision_245 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_242 p) else (t11Decision_244 p)

private def t11Decision_246 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c36 else t11Certificate_c0

private def t11Decision_247 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_246 p) else t11Certificate_c0

private def t11Decision_248 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_245 p) else (t11Decision_247 p)

private def t11Decision_249 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_240 p) else (t11Decision_248 p)

private def t11Decision_250 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_237 p) else (t11Decision_249 p)

private def t11Decision_251 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_231 p) else (t11Decision_250 p)

private def t11Decision_252 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_209 p) else (t11Decision_251 p)

private def t11Decision_253 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_170 p) else (t11Decision_252 p)

private def t11Decision_254 (p : Fin 11 → Bool) : T11Certificate :=
  if p 1 then (t11Decision_103 p) else (t11Decision_253 p)

private def t11Decision_255 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c155 else t11Certificate_c102

private def t11Decision_256 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c135 else t11Certificate_c13

private def t11Decision_257 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_255 p) else (t11Decision_256 p)

private def t11Decision_258 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then t11Certificate_c49 else (t11Decision_257 p)

private def t11Decision_259 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then t11Certificate_c48 else (t11Decision_258 p)

private def t11Decision_260 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c55 else (t11Decision_259 p)

private def t11Decision_261 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c86 else t11Certificate_c75

private def t11Decision_262 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_261 p) else t11Certificate_c75

private def t11Decision_263 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c125 else t11Certificate_c0

private def t11Decision_264 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c127 else t11Certificate_c24

private def t11Decision_265 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_263 p) else (t11Decision_264 p)

private def t11Decision_266 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c118 else t11Certificate_c14

private def t11Decision_267 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_265 p) else (t11Decision_266 p)

private def t11Decision_268 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_262 p) else (t11Decision_267 p)

private def t11Decision_269 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c125 else t11Certificate_c25

private def t11Decision_270 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c86 else (t11Decision_269 p)

private def t11Decision_271 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c115 else t11Certificate_c15

private def t11Decision_272 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c76 else (t11Decision_271 p)

private def t11Decision_273 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_270 p) else (t11Decision_272 p)

private def t11Decision_274 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c155 else t11Certificate_c115

private def t11Decision_275 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c115 else (t11Decision_274 p)

private def t11Decision_276 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_275 p) else t11Certificate_c13

private def t11Decision_277 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_273 p) else (t11Decision_276 p)

private def t11Decision_278 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_268 p) else (t11Decision_277 p)

private def t11Decision_279 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_260 p) else (t11Decision_278 p)

private def t11Decision_280 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c34 else (t11Decision_279 p)

private def t11Decision_281 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c142 else t11Certificate_c50

private def t11Decision_282 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_281 p) else t11Certificate_c142

private def t11Decision_283 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then t11Certificate_c118 else (t11Decision_282 p)

private def t11Decision_284 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then t11Certificate_c107 else t11Certificate_c3

private def t11Decision_285 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_284 p) else t11Certificate_c50

private def t11Decision_286 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then t11Certificate_c2 else t11Certificate_c0

private def t11Decision_287 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c102 else (t11Decision_286 p)

private def t11Decision_288 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_285 p) else (t11Decision_287 p)

private def t11Decision_289 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_283 p) else (t11Decision_288 p)

private def t11Decision_290 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c65 else (t11Decision_289 p)

private def t11Decision_291 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then t11Certificate_c57 else (t11Decision_290 p)

private def t11Decision_292 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c128 else t11Certificate_c3

private def t11Decision_293 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c88 else (t11Decision_292 p)

private def t11Decision_294 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then t11Certificate_c79 else t11Certificate_c96

private def t11Decision_295 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_294 p) else t11Certificate_c3

private def t11Decision_296 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c132 else (t11Decision_295 p)

private def t11Decision_297 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c118 else t11Certificate_c79

private def t11Decision_298 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_297 p) else t11Certificate_c79

private def t11Decision_299 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c118 else t11Certificate_c3

private def t11Decision_300 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_299 p) else t11Certificate_c3

private def t11Decision_301 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_298 p) else (t11Decision_300 p)

private def t11Decision_302 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_296 p) else (t11Decision_301 p)

private def t11Decision_303 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_293 p) else (t11Decision_302 p)

private def t11Decision_304 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c116 else t11Certificate_c2

private def t11Decision_305 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c100 else (t11Decision_304 p)

private def t11Decision_306 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c127 else t11Certificate_c2

private def t11Decision_307 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_305 p) else (t11Decision_306 p)

private def t11Decision_308 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c95 else t11Certificate_c2

private def t11Decision_309 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_308 p) else t11Certificate_c2

private def t11Decision_310 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c118 else (t11Decision_309 p)

private def t11Decision_311 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_307 p) else (t11Decision_310 p)

private def t11Decision_312 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c96 else t11Certificate_c154

private def t11Decision_313 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_312 p) else t11Certificate_c115

private def t11Decision_314 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c96 else t11Certificate_c21

private def t11Decision_315 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_314 p) else t11Certificate_c21

private def t11Decision_316 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c96 else t11Certificate_c31

private def t11Decision_317 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_316 p) else t11Certificate_c0

private def t11Decision_318 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_315 p) else (t11Decision_317 p)

private def t11Decision_319 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_313 p) else (t11Decision_318 p)

private def t11Decision_320 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_311 p) else (t11Decision_319 p)

private def t11Decision_321 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_303 p) else (t11Decision_320 p)

private def t11Decision_322 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_291 p) else (t11Decision_321 p)

private def t11Decision_323 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_280 p) else (t11Decision_322 p)

private def t11Decision_324 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c59 else t11Certificate_c86

private def t11Decision_325 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_324 p) else t11Certificate_c86

private def t11Decision_326 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c59 else t11Certificate_c88

private def t11Decision_327 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_326 p) else t11Certificate_c88

private def t11Decision_328 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_325 p) else (t11Decision_327 p)

private def t11Decision_329 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c59 else t11Certificate_c125

private def t11Decision_330 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_329 p) else t11Certificate_c125

private def t11Decision_331 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c59 else t11Certificate_c128

private def t11Decision_332 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_331 p) else t11Certificate_c128

private def t11Decision_333 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_330 p) else (t11Decision_332 p)

private def t11Decision_334 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c59 else t11Certificate_c0

private def t11Decision_335 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c0 else t11Certificate_c39

private def t11Decision_336 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_334 p) else (t11Decision_335 p)

private def t11Decision_337 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then t11Certificate_c59 else t11Certificate_c69

private def t11Decision_338 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_337 p) else t11Certificate_c43

private def t11Decision_339 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_336 p) else (t11Decision_338 p)

private def t11Decision_340 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c59 else t11Certificate_c22

private def t11Decision_341 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_340 p) else t11Certificate_c22

private def t11Decision_342 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_339 p) else (t11Decision_341 p)

private def t11Decision_343 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_333 p) else (t11Decision_342 p)

private def t11Decision_344 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_328 p) else (t11Decision_343 p)

private def t11Decision_345 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c133 else t11Certificate_c0

private def t11Decision_346 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_345 p) else (t11Decision_219 p)

private def t11Decision_347 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c133 else t11Certificate_c63

private def t11Decision_348 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_347 p) else t11Certificate_c63

private def t11Decision_349 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_346 p) else (t11Decision_348 p)

private def t11Decision_350 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c109 else t11Certificate_c53

private def t11Decision_351 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c13 else (t11Decision_350 p)

private def t11Decision_352 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c143 else (t11Decision_351 p)

private def t11Decision_353 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_349 p) else (t11Decision_352 p)

private def t11Decision_354 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then t11Certificate_c59 else (t11Decision_353 p)

private def t11Decision_355 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c97 else t11Certificate_c44

private def t11Decision_356 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_355 p) else t11Certificate_c39

private def t11Decision_357 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c133 else (t11Decision_356 p)

private def t11Decision_358 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c97 else t11Certificate_c21

private def t11Decision_359 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_358 p) else t11Certificate_c21

private def t11Decision_360 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_357 p) else (t11Decision_359 p)

private def t11Decision_361 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c120 else t11Certificate_c24

private def t11Decision_362 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c82 else (t11Decision_361 p)

private def t11Decision_363 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c152 else t11Certificate_c13

private def t11Decision_364 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_363 p) else t11Certificate_c13

private def t11Decision_365 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_362 p) else (t11Decision_364 p)

private def t11Decision_366 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c152 else t11Certificate_c21

private def t11Decision_367 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_366 p) else t11Certificate_c21

private def t11Decision_368 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_365 p) else (t11Decision_367 p)

private def t11Decision_369 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_360 p) else (t11Decision_368 p)

private def t11Decision_370 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_354 p) else (t11Decision_369 p)

private def t11Decision_371 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_344 p) else (t11Decision_370 p)

private def t11Decision_372 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c132 else t11Certificate_c97

private def t11Decision_373 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c133 else t11Certificate_c97

private def t11Decision_374 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_373 p) else t11Certificate_c97

private def t11Decision_375 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_372 p) else (t11Decision_374 p)

private def t11Decision_376 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c67 else (t11Decision_375 p)

private def t11Decision_377 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c132 else t11Certificate_c95

private def t11Decision_378 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c133 else t11Certificate_c95

private def t11Decision_379 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_378 p) else t11Certificate_c95

private def t11Decision_380 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_377 p) else (t11Decision_379 p)

private def t11Decision_381 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_376 p) else (t11Decision_380 p)

private def t11Decision_382 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c67 else t11Certificate_c132

private def t11Decision_383 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_382 p) else t11Certificate_c132

private def t11Decision_384 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c14 else t11Certificate_c12

private def t11Decision_385 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c67 else (t11Decision_384 p)

private def t11Decision_386 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c8 else t11Certificate_c12

private def t11Decision_387 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_385 p) else (t11Decision_386 p)

private def t11Decision_388 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_383 p) else (t11Decision_387 p)

private def t11Decision_389 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c133 else t11Certificate_c135

private def t11Decision_390 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_389 p) else t11Certificate_c63

private def t11Decision_391 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then t11Certificate_c67 else (t11Decision_390 p)

private def t11Decision_392 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then t11Certificate_c14 else t11Certificate_c31

private def t11Decision_393 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c133 else (t11Decision_392 p)

private def t11Decision_394 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_393 p) else t11Certificate_c31

private def t11Decision_395 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_391 p) else (t11Decision_394 p)

private def t11Decision_396 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_388 p) else (t11Decision_395 p)

private def t11Decision_397 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_381 p) else (t11Decision_396 p)

private def t11Decision_398 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c14 else t11Certificate_c102

private def t11Decision_399 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_398 p) else t11Certificate_c107

private def t11Decision_400 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_399 p) else t11Certificate_c51

private def t11Decision_401 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c119 else (t11Decision_384 p)

private def t11Decision_402 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c80 else (t11Decision_401 p)

private def t11Decision_403 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_400 p) else (t11Decision_402 p)

private def t11Decision_404 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c135 else t11Certificate_c8

private def t11Decision_405 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c102 else (t11Decision_404 p)

private def t11Decision_406 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_405 p) else t11Certificate_c8

private def t11Decision_407 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c135 else t11Certificate_c12

private def t11Decision_408 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c102 else (t11Decision_407 p)

private def t11Decision_409 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_408 p) else t11Certificate_c12

private def t11Decision_410 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_406 p) else (t11Decision_409 p)

private def t11Decision_411 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_403 p) else (t11Decision_410 p)

private def t11Decision_412 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c14 else t11Certificate_c108

private def t11Decision_413 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_412 p) else t11Certificate_c52

private def t11Decision_414 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c120 else t11Certificate_c14

private def t11Decision_415 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c82 else (t11Decision_414 p)

private def t11Decision_416 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_413 p) else (t11Decision_415 p)

private def t11Decision_417 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c102 else (t11Decision_256 p)

private def t11Decision_418 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_417 p) else (t11Decision_364 p)

private def t11Decision_419 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_416 p) else (t11Decision_418 p)

private def t11Decision_420 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c135 else t11Certificate_c0

private def t11Decision_421 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c102 else (t11Decision_420 p)

private def t11Decision_422 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c152 else t11Certificate_c0

private def t11Decision_423 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_422 p) else t11Certificate_c0

private def t11Decision_424 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_421 p) else (t11Decision_423 p)

private def t11Decision_425 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_419 p) else (t11Decision_424 p)

private def t11Decision_426 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_411 p) else (t11Decision_425 p)

private def t11Decision_427 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_397 p) else (t11Decision_426 p)

private def t11Decision_428 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_371 p) else (t11Decision_427 p)

private def t11Decision_429 (p : Fin 11 → Bool) : T11Certificate :=
  if p 1 then (t11Decision_323 p) else (t11Decision_428 p)

private def t11Decision_430 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c125 else t11Certificate_c9

private def t11Decision_431 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c86 else (t11Decision_430 p)

private def t11Decision_432 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c122 else t11Certificate_c7

private def t11Decision_433 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c75 else (t11Decision_432 p)

private def t11Decision_434 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c153 else t11Certificate_c115

private def t11Decision_435 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_434 p) else t11Certificate_c19

private def t11Decision_436 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_433 p) else (t11Decision_435 p)

private def t11Decision_437 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_431 p) else (t11Decision_436 p)

private def t11Decision_438 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c55 else (t11Decision_437 p)

private def t11Decision_439 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c41 else (t11Decision_438 p)

private def t11Decision_440 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c100 else t11Certificate_c2

private def t11Decision_441 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c112 else t11Certificate_c2

private def t11Decision_442 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_441 p) else t11Certificate_c2

private def t11Decision_443 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_440 p) else (t11Decision_442 p)

private def t11Decision_444 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then t11Certificate_c3 else (t11Decision_443 p)

private def t11Decision_445 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c122 else (t11Decision_444 p)

private def t11Decision_446 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c146 else t11Certificate_c3

private def t11Decision_447 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_446 p) else t11Certificate_c3

private def t11Decision_448 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c98 else (t11Decision_447 p)

private def t11Decision_449 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c110 else t11Certificate_c123

private def t11Decision_450 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_449 p) else t11Certificate_c123

private def t11Decision_451 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c110 else t11Certificate_c3

private def t11Decision_452 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_451 p) else t11Certificate_c3

private def t11Decision_453 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_450 p) else (t11Decision_452 p)

private def t11Decision_454 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_448 p) else (t11Decision_453 p)

private def t11Decision_455 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c151 else t11Certificate_c115

private def t11Decision_456 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_455 p) else t11Certificate_c36

private def t11Decision_457 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c98 else (t11Decision_456 p)

private def t11Decision_458 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c143 else t11Certificate_c53

private def t11Decision_459 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c110 else (t11Decision_458 p)

private def t11Decision_460 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c156 else t11Certificate_c115

private def t11Decision_461 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_460 p) else t11Certificate_c0

private def t11Decision_462 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_459 p) else (t11Decision_461 p)

private def t11Decision_463 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_457 p) else (t11Decision_462 p)

private def t11Decision_464 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_454 p) else (t11Decision_463 p)

private def t11Decision_465 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_445 p) else (t11Decision_464 p)

private def t11Decision_466 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_439 p) else (t11Decision_465 p)

private def t11Decision_467 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then t11Certificate_c99 else t11Certificate_c101

private def t11Decision_468 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c86 else (t11Decision_467 p)

private def t11Decision_469 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c134 else t11Certificate_c99

private def t11Decision_470 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_469 p) else t11Certificate_c99

private def t11Decision_471 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c134 else t11Certificate_c90

private def t11Decision_472 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_471 p) else t11Certificate_c90

private def t11Decision_473 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_470 p) else (t11Decision_472 p)

private def t11Decision_474 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_468 p) else (t11Decision_473 p)

private def t11Decision_475 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then t11Certificate_c125 else t11Certificate_c134

private def t11Decision_476 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then t11Certificate_c5 else t11Certificate_c7

private def t11Decision_477 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c68 else t11Certificate_c39

private def t11Decision_478 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_476 p) else (t11Decision_477 p)

private def t11Decision_479 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_475 p) else (t11Decision_478 p)

private def t11Decision_480 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c149 else t11Certificate_c5

private def t11Decision_481 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_480 p) else t11Certificate_c5

private def t11Decision_482 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c145 else t11Certificate_c36

private def t11Decision_483 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_482 p) else t11Certificate_c36

private def t11Decision_484 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_481 p) else (t11Decision_483 p)

private def t11Decision_485 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c146 else t11Certificate_c36

private def t11Decision_486 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_485 p) else t11Certificate_c36

private def t11Decision_487 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_486 p) else t11Certificate_c36

private def t11Decision_488 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_484 p) else (t11Decision_487 p)

private def t11Decision_489 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_479 p) else (t11Decision_488 p)

private def t11Decision_490 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_474 p) else (t11Decision_489 p)

private def t11Decision_491 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c125 else t11Certificate_c5

private def t11Decision_492 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c86 else (t11Decision_491 p)

private def t11Decision_493 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c111 else t11Certificate_c5

private def t11Decision_494 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_493 p) else t11Certificate_c5

private def t11Decision_495 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_492 p) else (t11Decision_494 p)

private def t11Decision_496 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c7 else t11Certificate_c53

private def t11Decision_497 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c145 else (t11Decision_496 p)

private def t11Decision_498 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c111 else (t11Decision_497 p)

private def t11Decision_499 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c7 else t11Certificate_c85

private def t11Decision_500 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c124 else t11Certificate_c7

private def t11Decision_501 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_499 p) else (t11Decision_500 p)

private def t11Decision_502 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_501 p) else (t11Decision_423 p)

private def t11Decision_503 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_498 p) else (t11Decision_502 p)

private def t11Decision_504 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_495 p) else (t11Decision_503 p)

private def t11Decision_505 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c125 else t11Certificate_c19

private def t11Decision_506 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c86 else (t11Decision_505 p)

private def t11Decision_507 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c143 else t11Certificate_c19

private def t11Decision_508 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c152 else t11Certificate_c19

private def t11Decision_509 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_508 p) else t11Certificate_c19

private def t11Decision_510 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_507 p) else (t11Decision_509 p)

private def t11Decision_511 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_506 p) else (t11Decision_510 p)

private def t11Decision_512 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c146 else t11Certificate_c53

private def t11Decision_513 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c113 else (t11Decision_512 p)

private def t11Decision_514 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c143 else (t11Decision_350 p)

private def t11Decision_515 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_513 p) else (t11Decision_514 p)

private def t11Decision_516 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_515 p) else (t11Decision_423 p)

private def t11Decision_517 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_511 p) else (t11Decision_516 p)

private def t11Decision_518 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_504 p) else (t11Decision_517 p)

private def t11Decision_519 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_490 p) else (t11Decision_518 p)

private def t11Decision_520 (p : Fin 11 → Bool) : T11Certificate :=
  if p 1 then (t11Decision_466 p) else (t11Decision_519 p)

private def t11Decision_521 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then t11Certificate_c9 else t11Certificate_c7

private def t11Decision_522 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c130 else (t11Decision_521 p)

private def t11Decision_523 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_522 p) else t11Certificate_c61

private def t11Decision_524 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_523 p) else t11Certificate_c29

private def t11Decision_525 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c75 else (t11Decision_521 p)

private def t11Decision_526 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c48 else (t11Decision_525 p)

private def t11Decision_527 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_524 p) else (t11Decision_526 p)

private def t11Decision_528 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c130 else t11Certificate_c3

private def t11Decision_529 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_528 p) else t11Certificate_c3

private def t11Decision_530 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c90 else t11Certificate_c2

private def t11Decision_531 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c130 else (t11Decision_530 p)

private def t11Decision_532 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c135 else t11Certificate_c2

private def t11Decision_533 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c102 else (t11Decision_532 p)

private def t11Decision_534 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_533 p) else (t11Decision_304 p)

private def t11Decision_535 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_531 p) else (t11Decision_534 p)

private def t11Decision_536 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_529 p) else (t11Decision_535 p)

private def t11Decision_537 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_527 p) else (t11Decision_536 p)

private def t11Decision_538 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c131 else t11Certificate_c9

private def t11Decision_539 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_538 p) else t11Certificate_c62

private def t11Decision_540 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_539 p) else t11Certificate_c30

private def t11Decision_541 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c76 else t11Certificate_c9

private def t11Decision_542 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then t11Certificate_c49 else (t11Decision_541 p)

private def t11Decision_543 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_540 p) else (t11Decision_542 p)

private def t11Decision_544 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c131 else t11Certificate_c3

private def t11Decision_545 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_544 p) else t11Certificate_c3

private def t11Decision_546 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_543 p) else (t11Decision_545 p)

private def t11Decision_547 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c139 else t11Certificate_c90

private def t11Decision_548 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_547 p) else t11Certificate_c90

private def t11Decision_549 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c139 else t11Certificate_c102

private def t11Decision_550 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_549 p) else t11Certificate_c102

private def t11Decision_551 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_548 p) else (t11Decision_550 p)

private def t11Decision_552 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c139 else t11Certificate_c135

private def t11Decision_553 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then t11Certificate_c60 else t11Certificate_c0

private def t11Decision_554 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_552 p) else (t11Decision_553 p)

private def t11Decision_555 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_551 p) else (t11Decision_554 p)

private def t11Decision_556 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c90 else t11Certificate_c115

private def t11Decision_557 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_556 p) else t11Certificate_c115

private def t11Decision_558 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_434 p) else (t11Decision_557 p)

private def t11Decision_559 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c90 else t11Certificate_c0

private def t11Decision_560 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_559 p) else t11Certificate_c0

private def t11Decision_561 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_558 p) else (t11Decision_560 p)

private def t11Decision_562 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_555 p) else (t11Decision_561 p)

private def t11Decision_563 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_546 p) else (t11Decision_562 p)

private def t11Decision_564 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_537 p) else (t11Decision_563 p)

private def t11Decision_565 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c159 else t11Certificate_c5

private def t11Decision_566 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_565 p) else t11Certificate_c5

private def t11Decision_567 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_480 p) else (t11Decision_566 p)

private def t11Decision_568 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c5 else (t11Decision_567 p)

private def t11Decision_569 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c147 else t11Certificate_c7

private def t11Decision_570 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c157 else t11Certificate_c7

private def t11Decision_571 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_570 p) else t11Certificate_c7

private def t11Decision_572 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_569 p) else (t11Decision_571 p)

private def t11Decision_573 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c90 else t11Certificate_c60

private def t11Decision_574 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c147 else (t11Decision_573 p)

private def t11Decision_575 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c157 else t11Certificate_c90

private def t11Decision_576 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_575 p) else t11Certificate_c0

private def t11Decision_577 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_574 p) else (t11Decision_576 p)

private def t11Decision_578 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_572 p) else (t11Decision_577 p)

private def t11Decision_579 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_568 p) else (t11Decision_578 p)

private def t11Decision_580 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c90 else t11Certificate_c135

private def t11Decision_581 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c150 else (t11Decision_580 p)

private def t11Decision_582 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then t11Certificate_c148 else (t11Decision_581 p)

private def t11Decision_583 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c8 else t11Certificate_c60

private def t11Decision_584 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_583 p) else t11Certificate_c60

private def t11Decision_585 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c90 else (t11Decision_584 p)

private def t11Decision_586 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then (t11Decision_582 p) else (t11Decision_585 p)

private def t11Decision_587 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c158 else t11Certificate_c90

private def t11Decision_588 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c160 else t11Certificate_c90

private def t11Decision_589 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then (t11Decision_588 p) else t11Certificate_c90

private def t11Decision_590 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_587 p) else (t11Decision_589 p)

private def t11Decision_591 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c8 else t11Certificate_c0

private def t11Decision_592 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_591 p) else t11Certificate_c0

private def t11Decision_593 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then (t11Decision_590 p) else (t11Decision_592 p)

private def t11Decision_594 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_586 p) else (t11Decision_593 p)

private def t11Decision_595 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_579 p) else (t11Decision_594 p)

private def t11Decision_596 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c7 else (t11Decision_424 p)

private def t11Decision_597 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then t11Certificate_c5 else (t11Decision_596 p)

private def t11Decision_598 (p : Fin 11 → Bool) : T11Certificate :=
  if p 10 then t11Certificate_c135 else (t11Decision_592 p)

private def t11Decision_599 (p : Fin 11 → Bool) : T11Certificate :=
  if p 9 then t11Certificate_c102 else (t11Decision_598 p)

private def t11Decision_600 (p : Fin 11 → Bool) : T11Certificate :=
  if p 4 then t11Certificate_c8 else (t11Decision_423 p)

private def t11Decision_601 (p : Fin 11 → Bool) : T11Certificate :=
  if p 3 then (t11Decision_600 p) else (t11Decision_423 p)

private def t11Decision_602 (p : Fin 11 → Bool) : T11Certificate :=
  if p 8 then (t11Decision_599 p) else (t11Decision_601 p)

private def t11Decision_603 (p : Fin 11 → Bool) : T11Certificate :=
  if p 2 then (t11Decision_597 p) else (t11Decision_602 p)

private def t11Decision_604 (p : Fin 11 → Bool) : T11Certificate :=
  if p 7 then (t11Decision_595 p) else (t11Decision_603 p)

private def t11Decision_605 (p : Fin 11 → Bool) : T11Certificate :=
  if p 1 then (t11Decision_564 p) else (t11Decision_604 p)

private def t11Decision_606 (p : Fin 11 → Bool) : T11Certificate :=
  if p 6 then (t11Decision_520 p) else (t11Decision_605 p)

private def t11Decision_607 (p : Fin 11 → Bool) : T11Certificate :=
  if p 5 then (t11Decision_429 p) else (t11Decision_606 p)

private def t11Decision_608 (p : Fin 11 → Bool) : T11Certificate :=
  if p 0 then (t11Decision_254 p) else (t11Decision_607 p)

private def T11PatternCertificate (p : Fin 11 → Bool) : T11Certificate := t11Decision_608 p

private def T11PatternBlock (p : Fin 5 → Bool) (q : Fin 6 → Bool) : Fin 11 → Bool :=
  ![p 0, p 1, p 2, p 3, p 4, q 0, q 1, q 2, q 3, q 4, q 5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_0 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, false, false, false, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, false, false, false, false] q)).Valid (T11PatternBlock ![false, false, false, false, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_1 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, false, false, false, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, false, false, false, false] q)).Valid (T11PatternBlock ![true, false, false, false, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_2 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, true, false, false, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, true, false, false, false] q)).Valid (T11PatternBlock ![false, true, false, false, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_3 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, true, false, false, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, true, false, false, false] q)).Valid (T11PatternBlock ![true, true, false, false, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_4 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, false, true, false, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, false, true, false, false] q)).Valid (T11PatternBlock ![false, false, true, false, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_5 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, false, true, false, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, false, true, false, false] q)).Valid (T11PatternBlock ![true, false, true, false, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_6 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, true, true, false, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, true, true, false, false] q)).Valid (T11PatternBlock ![false, true, true, false, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_7 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, true, true, false, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, true, true, false, false] q)).Valid (T11PatternBlock ![true, true, true, false, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_8 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, false, false, true, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, false, false, true, false] q)).Valid (T11PatternBlock ![false, false, false, true, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_9 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, false, false, true, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, false, false, true, false] q)).Valid (T11PatternBlock ![true, false, false, true, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_10 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, true, false, true, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, true, false, true, false] q)).Valid (T11PatternBlock ![false, true, false, true, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_11 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, true, false, true, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, true, false, true, false] q)).Valid (T11PatternBlock ![true, true, false, true, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_12 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, false, true, true, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, false, true, true, false] q)).Valid (T11PatternBlock ![false, false, true, true, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_13 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, false, true, true, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, false, true, true, false] q)).Valid (T11PatternBlock ![true, false, true, true, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_14 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, true, true, true, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, true, true, true, false] q)).Valid (T11PatternBlock ![false, true, true, true, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_15 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, true, true, true, false] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, true, true, true, false] q)).Valid (T11PatternBlock ![true, true, true, true, false] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_16 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, false, false, false, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, false, false, false, true] q)).Valid (T11PatternBlock ![false, false, false, false, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_17 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, false, false, false, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, false, false, false, true] q)).Valid (T11PatternBlock ![true, false, false, false, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_18 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, true, false, false, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, true, false, false, true] q)).Valid (T11PatternBlock ![false, true, false, false, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_19 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, true, false, false, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, true, false, false, true] q)).Valid (T11PatternBlock ![true, true, false, false, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_20 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, false, true, false, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, false, true, false, true] q)).Valid (T11PatternBlock ![false, false, true, false, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_21 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, false, true, false, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, false, true, false, true] q)).Valid (T11PatternBlock ![true, false, true, false, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_22 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, true, true, false, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, true, true, false, true] q)).Valid (T11PatternBlock ![false, true, true, false, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_23 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, true, true, false, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, true, true, false, true] q)).Valid (T11PatternBlock ![true, true, true, false, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_24 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, false, false, true, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, false, false, true, true] q)).Valid (T11PatternBlock ![false, false, false, true, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_25 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, false, false, true, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, false, false, true, true] q)).Valid (T11PatternBlock ![true, false, false, true, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_26 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, true, false, true, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, true, false, true, true] q)).Valid (T11PatternBlock ![false, true, false, true, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_27 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, true, false, true, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, true, false, true, true] q)).Valid (T11PatternBlock ![true, true, false, true, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_28 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, false, true, true, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, false, true, true, true] q)).Valid (T11PatternBlock ![false, false, true, true, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_29 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, false, true, true, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, false, true, true, true] q)).Valid (T11PatternBlock ![true, false, true, true, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_30 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![false, true, true, true, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![false, true, true, true, true] q)).Valid (T11PatternBlock ![false, true, true, true, true] q) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked_31 :
    ∀ q : Fin 6 → Bool, T11GoodPattern (T11PatternBlock ![true, true, true, true, true] q) ∨
      (T11PatternCertificate (T11PatternBlock ![true, true, true, true, true] q)).Valid (T11PatternBlock ![true, true, true, true, true] q) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem T11PatternCertificate_checked :
    ∀ p : Fin 11 → Bool, T11GoodPattern p ∨ (T11PatternCertificate p).Valid p := by
  intro p
  suffices h : T11GoodPattern (T11PatternBlock ![p 0, p 1, p 2, p 3, p 4] ![p 5, p 6, p 7, p 8, p 9, p 10]) ∨
      (T11PatternCertificate (T11PatternBlock ![p 0, p 1, p 2, p 3, p 4] ![p 5, p 6, p 7, p 8, p 9, p 10])).Valid
        (T11PatternBlock ![p 0, p 1, p 2, p 3, p 4] ![p 5, p 6, p 7, p 8, p 9, p 10]) by
    have heq : T11PatternBlock ![p 0, p 1, p 2, p 3, p 4] ![p 5, p 6, p 7, p 8, p 9, p 10] = p := by
      funext i
      fin_cases i <;> rfl
    simpa only [heq] using h
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;> cases h4 : p 4
  · exact T11PatternCertificate_checked_0 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_16 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_8 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_24 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_4 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_20 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_12 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_28 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_2 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_18 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_10 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_26 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_6 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_22 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_14 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_30 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_1 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_17 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_9 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_25 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_5 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_21 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_13 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_29 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_3 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_19 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_11 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_27 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_7 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_23 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_15 ![p 5, p 6, p 7, p 8, p 9, p 10]
  · exact T11PatternCertificate_checked_31 ![p 5, p 6, p 7, p 8, p 9, p 10]

/-- Every admissible one-vertex extension has one of the three certified shapes. -/
theorem T11Extension_goodPattern (p : Fin 11 → Bool)
    (h : Admissible (T11Extension p)) : T11GoodPattern p := by
  rcases T11PatternCertificate_checked p with hgood | hcert
  · exact hgood
  · generalize hc : T11PatternCertificate p = c at hcert
    cases c with
    | hole f =>
      exact False.elim (h.2 5 (by decide) (by decide)
        ⟨{ toFun := f, inj' := hcert.1, map_rel_iff' := hcert.2 _ _ }⟩)
    | forbidden f =>
      exact False.elim (h.1
        ⟨{ toFun := f, inj' := hcert.1, map_rel_iff' := hcert.2 _ _ }⟩)

end TwoP3
