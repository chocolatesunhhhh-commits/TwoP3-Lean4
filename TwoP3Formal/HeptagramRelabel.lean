import TwoP3Formal.HeptagramSystems

/-! Rotation and reflection of actual heptagram systems and attachments. -/
namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

private theorem shift_minus (a t r k : Fin 7) :
    a - r = (t - r) - k ↔ a = t - k := by
  rw [sub_eq_iff_eq_add]
  have he : (t - r - k) + r = t - k := by ring
  rw [he]

private theorem shift_plus (a t r k : Fin 7) :
    a - r = (t - r) + k ↔ a = t + k := by
  rw [sub_eq_iff_eq_add]
  have he : (t - r + k) + r = t + k := by ring
  rw [he]

private theorem reflect_minus (a t k : Fin 7) : -a = -t - k ↔ a = t + k := by
  rw [neg_eq_iff_eq_neg]
  have he : -(-t - k) = t + k := by ring
  rw [he]

private theorem reflect_plus (a t k : Fin 7) : -a = -t + k ↔ a = t - k := by
  rw [neg_eq_iff_eq_neg]
  have he : -(-t + k) = t - k := by ring
  rw [he]

theorem ThreeConsecutive.rotate_iff (t i r : Fin 7) :
    ThreeConsecutive (t - r) (i - r) ↔ ThreeConsecutive t i := by
  simp only [ThreeConsecutive, shift_minus, shift_plus, sub_left_inj]

theorem ThreeConsecutive.reflect_iff (t i : Fin 7) :
    ThreeConsecutive (-t) (-i) ↔ ThreeConsecutive t i := by
  simp only [ThreeConsecutive, reflect_minus, reflect_plus, neg_inj]
  tauto

namespace HeptagramBagSystem

/-- Rotate all seven bag indices by subtracting `r`. -/
def rotate (H : HeptagramBagSystem G) (r : Fin 7) : HeptagramBagSystem G :=
  ⟨H.carrier, fun w => H.bag w - r, H.axioms.rotate r⟩

/-- Reverse the cyclic orientation of the bag indices. -/
def reflect (H : HeptagramBagSystem G) : HeptagramBagSystem G :=
  ⟨H.carrier, fun w => -H.bag w, H.axioms.reflect⟩

@[simp] theorem rotate_carrier (H : HeptagramBagSystem G) (r : Fin 7) :
    (H.rotate r).carrier = H.carrier := rfl
@[simp] theorem rotate_bag (H : HeptagramBagSystem G) (r : Fin 7) (w : H.carrier) :
    (H.rotate r).bag w = H.bag w - r := rfl
@[simp] theorem reflect_carrier (H : HeptagramBagSystem G) :
    H.reflect.carrier = H.carrier := rfl
@[simp] theorem reflect_bag (H : HeptagramBagSystem G) (w : H.carrier) :
    H.reflect.bag w = -H.bag w := rfl

@[simp] theorem rotate_zero (H : HeptagramBagSystem G) : H.rotate 0 = H := by
  cases H
  simp [rotate]

@[simp] theorem rotate_rotate (H : HeptagramBagSystem G) (r s : Fin 7) :
    (H.rotate r).rotate s = H.rotate (r + s) := by
  cases H
  simp only [rotate]
  congr 1
  funext w
  ring

@[simp] theorem rotate_rotate_neg (H : HeptagramBagSystem G) (r : Fin 7) :
    (H.rotate r).rotate (-r) = H := by simp

@[simp] theorem reflect_reflect (H : HeptagramBagSystem G) : H.reflect.reflect = H := by
  cases H
  simp [reflect]

@[simp] theorem isMaximal_rotate_iff (H : HeptagramBagSystem G) (r : Fin 7) :
    (H.rotate r).IsMaximal ↔ H.IsMaximal := Iff.rfl
@[simp] theorem isMaximal_reflect_iff (H : HeptagramBagSystem G) :
    H.reflect.IsMaximal ↔ H.IsMaximal := Iff.rfl
@[simp] theorem isCompleteVertex_rotate_iff (H : HeptagramBagSystem G) (r : Fin 7) (v : V) :
    (H.rotate r).IsCompleteVertex v ↔ H.IsCompleteVertex v := Iff.rfl
@[simp] theorem isCompleteVertex_reflect_iff (H : HeptagramBagSystem G) (v : V) :
    H.reflect.IsCompleteVertex v ↔ H.IsCompleteVertex v := Iff.rfl

@[simp] theorem meetsBag_rotate_iff (H : HeptagramBagSystem G) (r i : Fin 7) (v : V) :
    (H.rotate r).MeetsBag v (i - r) ↔ H.MeetsBag v i := by
  simp only [MeetsBag, rotate_bag, sub_left_inj]
  rfl

@[simp] theorem meetsBag_reflect_iff (H : HeptagramBagSystem G) (i : Fin 7) (v : V) :
    H.reflect.MeetsBag v (-i) ↔ H.MeetsBag v i := by
  simp only [MeetsBag, reflect_bag, neg_inj]
  rfl

variable {H : HeptagramBagSystem G} {t : Fin 7} {u v : V} {p : G.Walk u v}

theorem IsTail.rotate (hp : H.IsTail t p) (r : Fin 7) : (H.rotate r).IsTail (t - r) p := by
  refine {
    induced := hp.induced
    even_length := hp.even_length
    outside := hp.outside
    first_minus := ?_
    first_plus := ?_
    later_miss_opposite := ?_
    miss_near := ?_
    miss_one_two := ?_
    last_central := (H.meetsBag_rotate_iff r t v).mpr hp.last_central
    earlier_miss_central := ?_
    opposite_complete := ?_
    minus_misses_plus := ?_
    plus_misses_minus := ?_
    central_complete := ?_ }
  · obtain ⟨w, hw, huw⟩ := hp.first_minus
    exact ⟨w, (shift_minus _ _ _ _).mpr hw, huw⟩
  · obtain ⟨w, hw, huw⟩ := hp.first_plus
    exact ⟨w, (shift_plus _ _ _ _).mpr hw, huw⟩
  · intro k hk0 hkl w hw
    apply hp.later_miss_opposite k hk0 hkl w
    simpa only [rotate_bag, shift_minus, shift_plus] using hw
  · intro k hkl w hw
    apply hp.miss_near k hkl w
    simpa only [rotate_bag, shift_minus, shift_plus] using hw
  · obtain ⟨s, hs, hm⟩ := hp.miss_one_two
    refine ⟨s - r, ?_, ?_⟩
    · simpa only [shift_minus, shift_plus] using hs
    · intro k hkl w hw
      exact hm k hkl w (sub_left_inj.mp hw)
  · intro k hkl w hw
    exact hp.earlier_miss_central k hkl w (sub_left_inj.mp hw)
  · intro a b ha hua hb hub
    exact hp.opposite_complete a b ((shift_minus _ _ _ _).mp ha) hua
      ((shift_plus _ _ _ _).mp hb) hub
  · intro a b ha hua hb hub
    exact hp.minus_misses_plus a b ((shift_minus _ _ _ _).mp ha) hua
      ((shift_plus _ _ _ _).mp hb) hub
  · intro a b ha hua hb hub
    exact hp.plus_misses_minus a b ((shift_plus _ _ _ _).mp ha) hua
      ((shift_minus _ _ _ _).mp hb) hub
  · intro a b ha hua hb
    apply hp.central_complete a b (sub_left_inj.mp ha) hua
    simpa only [rotate_bag, shift_minus, shift_plus] using hb

theorem IsTail.reflect (hp : H.IsTail t p) : H.reflect.IsTail (-t) p := by
  refine {
    induced := hp.induced
    even_length := hp.even_length
    outside := hp.outside
    first_minus := ?_
    first_plus := ?_
    later_miss_opposite := ?_
    miss_near := ?_
    miss_one_two := ?_
    last_central := (H.meetsBag_reflect_iff t v).mpr hp.last_central
    earlier_miss_central := ?_
    opposite_complete := ?_
    minus_misses_plus := ?_
    plus_misses_minus := ?_
    central_complete := ?_ }
  · obtain ⟨w, hw, huw⟩ := hp.first_plus
    exact ⟨w, (reflect_minus _ _ _).mpr hw, huw⟩
  · obtain ⟨w, hw, huw⟩ := hp.first_minus
    exact ⟨w, (reflect_plus _ _ _).mpr hw, huw⟩
  · intro k hk0 hkl w hw
    apply hp.later_miss_opposite k hk0 hkl w
    simpa only [reflect_bag, reflect_minus, reflect_plus, or_comm] using hw
  · intro k hkl w hw
    apply hp.miss_near k hkl w
    simpa only [reflect_bag, reflect_minus, reflect_plus, or_comm] using hw
  · obtain ⟨s, hs, hm⟩ := hp.miss_one_two
    refine ⟨-s, ?_, ?_⟩
    · simpa only [reflect_minus, reflect_plus, or_comm] using hs
    · intro k hkl w hw
      exact hm k hkl w (neg_injective hw)
  · intro k hkl w hw
    exact hp.earlier_miss_central k hkl w (neg_injective hw)
  · intro a b ha hua hb hub
    exact (hp.opposite_complete b a ((reflect_plus _ _ _).mp hb) hub
      ((reflect_minus _ _ _).mp ha) hua).symm
  · intro a b ha hua hb hub
    exact hp.plus_misses_minus a b ((reflect_minus _ _ _).mp ha) hua
      ((reflect_plus _ _ _).mp hb) hub
  · intro a b ha hua hb hub
    exact hp.minus_misses_plus a b ((reflect_plus _ _ _).mp ha) hua
      ((reflect_minus _ _ _).mp hb) hub
  · intro a b ha hua hb
    apply hp.central_complete a b (neg_injective ha) hua
    simp only [reflect_bag, reflect_minus, reflect_plus] at hb
    tauto

@[simp] theorem isTail_rotate_iff (H : HeptagramBagSystem G) (r t : Fin 7)
    {u v : V} (p : G.Walk u v) :
    (H.rotate r).IsTail (t - r) p ↔ H.IsTail t p := by
  constructor
  · intro hp
    have hh := hp.rotate (-r)
    simpa using hh
  · exact fun hp => hp.rotate r

@[simp] theorem isTail_reflect_iff (H : HeptagramBagSystem G) (t : Fin 7)
    {u v : V} (p : G.Walk u v) : H.reflect.IsTail (-t) p ↔ H.IsTail t p := by
  constructor
  · intro hp
    have hh := hp.reflect
    simpa using hh
  · exact IsTail.reflect

@[simp] theorem isVVertex_rotate_iff (H : HeptagramBagSystem G) (r t : Fin 7) (v : V) :
    (H.rotate r).IsVVertex (t - r) v ↔ H.IsVVertex t v := by
  simp only [IsVVertex, isTail_rotate_iff]

@[simp] theorem isVVertex_reflect_iff (H : HeptagramBagSystem G) (t : Fin 7) (v : V) :
    H.reflect.IsVVertex (-t) v ↔ H.IsVVertex t v := by
  simp only [IsVVertex, isTail_reflect_iff]

theorem IsVVertex.rotate {H : HeptagramBagSystem G} {t : Fin 7} {v : V}
    (hv : H.IsVVertex t v) (r : Fin 7) : (H.rotate r).IsVVertex (t - r) v :=
  (H.isVVertex_rotate_iff r t v).mpr hv

theorem IsVVertex.reflect {H : HeptagramBagSystem G} {t : Fin 7} {v : V}
    (hv : H.IsVVertex t v) : H.reflect.IsVVertex (-t) v :=
  (H.isVVertex_reflect_iff t v).mpr hv

end HeptagramBagSystem
private theorem y_shift_support : ∀ t r i : Fin 7,
    YSupport t (i + r) ↔ YSupport (t - r) i := by decide +kernel

private theorem y_reflect_support : ∀ t i : Fin 7,
    YSupport t (-i) ↔ YSupport (-t) i := by decide +kernel

namespace IsYAttachment
variable {b : V → Fin 7} {N : V → Prop} {t : Fin 7}

/-- Rotate every label in the full Y-attachment definition. -/
theorem rotate (hy : IsYAttachment G b N t) (r : Fin 7) :
    IsYAttachment G (fun w => b w - r) N (t - r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have ho : OccupiedBag (fun w => b w - r) N i ↔ OccupiedBag b N (i + r) := by
      simp only [OccupiedBag, sub_eq_iff_eq_add]
    exact ho.trans ((hy.support (i + r)).trans (y_shift_support t r i))
  · intro a c ha hNa hc hNc
    exact hy.opposite_complete a c ((shift_minus _ _ _ _).mp ha) hNa
      ((shift_plus _ _ _ _).mp hc) hNc
  · intro a c ha hNa hc hNc
    exact hy.plus_misses_minus a c ((shift_plus _ _ _ _).mp ha) hNa
      ((shift_minus _ _ _ _).mp hc) hNc
  · intro a c ha hNa hc hNc
    exact hy.minus_misses_plus a c ((shift_minus _ _ _ _).mp ha) hNa
      ((shift_plus _ _ _ _).mp hc) hNc
  · intro a c ha hNa hc
    apply hy.central_complete a c (sub_left_inj.mp ha) hNa
    simpa only [shift_minus, shift_plus] using hc

/-- Reflect every label in the full Y-attachment definition. -/
theorem reflect (hy : IsYAttachment G b N t) : IsYAttachment G (fun w => -b w) N (-t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have ho : OccupiedBag (fun w => -b w) N i ↔ OccupiedBag b N (-i) := by
      simp only [OccupiedBag, neg_eq_iff_eq_neg]
    exact ho.trans ((hy.support (-i)).trans (y_reflect_support t i))
  · intro a c ha hNa hc hNc
    exact (hy.opposite_complete c a ((reflect_plus _ _ _).mp hc) hNc
      ((reflect_minus _ _ _).mp ha) hNa).symm
  · intro a c ha hNa hc hNc
    exact hy.minus_misses_plus a c ((reflect_plus _ _ _).mp ha) hNa
      ((reflect_minus _ _ _).mp hc) hNc
  · intro a c ha hNa hc hNc
    exact hy.plus_misses_minus a c ((reflect_minus _ _ _).mp ha) hNa
      ((reflect_plus _ _ _).mp hc) hNc
  · intro a c ha hNa hc
    apply hy.central_complete a c (neg_injective ha) hNa
    simp only [reflect_minus, reflect_plus] at hc
    tauto

@[simp] theorem rotate_iff (r t : Fin 7) :
    IsYAttachment G (fun w => b w - r) N (t - r) ↔ IsYAttachment G b N t := by
  constructor
  · intro hy
    have hh := hy.rotate (-r)
    simpa only [sub_neg_eq_add, sub_add_cancel] using hh
  · exact fun hy => hy.rotate r

@[simp] theorem reflect_iff (t : Fin 7) :
    IsYAttachment G (fun w => -b w) N (-t) ↔ IsYAttachment G b N t := by
  constructor
  · intro hy
    have hh := hy.reflect
    simpa only [neg_neg] using hh
  · exact reflect

end IsYAttachment

end TwoP3
