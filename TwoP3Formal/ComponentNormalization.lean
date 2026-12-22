import TwoP3Formal.ComponentSupport
import TwoP3Formal.FixedCoreColoring
import TwoP3Formal.OneTypeNoCrossing
import TwoP3Formal.LocalBoundaryParts

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem

@[simp] theorem occursIn_rotate_iff (H : HeptagramBagSystem G) (D : Set V) (r i : Fin 7) :
    (H.rotate r).OccursIn D (i-r) ↔ H.OccursIn D i := by
  simp only [OccursIn,isVVertex_rotate_iff]

theorem occursIn_rotate_add_iff (H : HeptagramBagSystem G) (D : Set V) (r i : Fin 7) :
    (H.rotate r).OccursIn D i ↔ H.OccursIn D (i+r) := by
  simpa only [add_sub_cancel_right] using H.occursIn_rotate_iff D r (i+r)

@[simp] theorem occursIn_reflect_iff (H : HeptagramBagSystem G) (D : Set V) (i : Fin 7) :
    H.reflect.OccursIn D (-i) ↔ H.OccursIn D i := by
  simp only [OccursIn,isVVertex_reflect_iff]

theorem occursIn_reflect_neg_iff (H : HeptagramBagSystem G) (D : Set V) (i : Fin 7) :
    H.reflect.OccursIn D i ↔ H.OccursIn D (-i) := by
  simpa only [neg_neg] using H.occursIn_reflect_iff D (-i)

@[simp] theorem neighborIndices_rotate_iff (H : HeptagramBagSystem G) (D : Set V) (r i : Fin 7) :
    i-r∈(H.rotate r).neighborIndices D ↔ i∈H.neighborIndices D := by
  rw [(H.rotate r).mem_neighborIndices,H.mem_neighborIndices]
  simp only [rotate_bag,sub_left_inj]
  rfl

theorem neighborIndices_rotate_add_iff (H : HeptagramBagSystem G) (D : Set V) (r i : Fin 7) :
    i∈(H.rotate r).neighborIndices D ↔ i+r∈H.neighborIndices D := by
  simpa only [add_sub_cancel_right] using H.neighborIndices_rotate_iff D r (i+r)

@[simp] theorem neighborIndices_reflect_iff (H : HeptagramBagSystem G) (D : Set V) (i : Fin 7) :
    -i∈H.reflect.neighborIndices D ↔ i∈H.neighborIndices D := by
  rw [H.reflect.mem_neighborIndices,H.mem_neighborIndices]
  simp only [reflect_bag,neg_inj]
  rfl

theorem neighborIndices_reflect_neg_iff (H : HeptagramBagSystem G) (D : Set V) (i : Fin 7) :
    i∈H.reflect.neighborIndices D ↔ -i∈H.neighborIndices D := by
  simpa only [neg_neg] using H.neighborIndices_reflect_iff D (-i)

structure SingleNormalizedComponent (H : HeptagramBagSystem G) (D : Set V) : Prop where
  occurs : H.OccursIn D 4
  only_type : ∀v∈D,∀i,H.IsVVertex i v → i=4
  support : ∀w : H.carrier,(∃x∈D,G.Adj x w) →
    H.bag w=0 ∨ H.bag w=1 ∨ H.bag w=2 ∨ H.bag w=4

structure DoubleNormalizedComponent (H : HeptagramBagSystem G) (D : Set V) : Prop where
  occurs_left : H.OccursIn D 4
  occurs_right : H.OccursIn D 5
  only_types : ∀v∈D,∀i,H.IsVVertex i v → i=4 ∨ i=5
  neighbor_indices : ∀i,i∈H.neighborIndices D ↔ i=0 ∨ i=1 ∨ i=2 ∨ i=4 ∨ i=5

def NormalizedComponentShape (H : HeptagramBagSystem G) (D : Set V) : Prop :=
  H.SingleNormalizedComponent D ∨ H.DoubleNormalizedComponent D

theorem NormalizedComponentShape.boolean_shape {H : HeptagramBagSystem G} {D : Set V}
    (h : H.NormalizedComponentShape D) :
    ∃two : Bool,
      (∀i,H.OccursIn D i ↔ i=4 ∨ two=true ∧ i=5) ∧
      ∀w : H.carrier,(∃x∈D,G.Adj x w) →
        H.bag w=0 ∨ H.bag w=1 ∨ H.bag w=2 ∨ H.bag w=4 ∨ two=true ∧ H.bag w=5 := by
  rcases h with h | h
  · refine ⟨false,?_,?_⟩
    · intro i
      simp only [Bool.false_eq_true,false_and,or_false]
      constructor
      · rintro ⟨v,hv,hi⟩
        exact h.only_type v hv i hi
      · intro hi
        exact hi ▸ h.occurs
    · intro w hw
      simpa only [Bool.false_eq_true,false_and,or_false] using h.support w hw
  · refine ⟨true,?_,?_⟩
    · intro i
      simp only [true_and]
      constructor
      · rintro ⟨v,hv,hi⟩
        exact h.only_types v hv i hi
      · intro hi
        exact hi.elim (fun he => he ▸ h.occurs_left) (fun he => he ▸ h.occurs_right)
    · intro w hw
      have hh := (h.neighbor_indices (H.bag w)).mp
        ((H.mem_neighborIndices D (H.bag w)).mpr ⟨w,rfl,hw⟩)
      simpa only [true_and] using hh

theorem NormalizedComponentShape.local_shape {H : HeptagramBagSystem G} {D : Set V}
    (h : H.NormalizedComponentShape D) :
    ∃two : Bool,
      (∀i, LocalActiveType two i ↔ H.OccursIn D i) ∧
      ∀w : H.carrier, (∃x∈D,G.Adj x w) →
        NormalizedBoundarySupport two (H.bag w) := by
  obtain ⟨two,ht,hs⟩ := h.boolean_shape
  exact ⟨two,fun i => (ht i).symm,hs⟩

theorem normalize_two_type_component (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {D : Set V} (hD : ClosedConnectedRegion G (H.carrier ∪ {x | H.IsCompleteVertex x}) D)
    {t : Fin 7} (ht0 : H.OccursIn D t) (ht1 : H.OccursIn D (t+1))
    (htypes : ∀v∈D,∀i,H.IsVVertex i v → i=t ∨ i=t+1) :
    (H.rotate (t-4)).DoubleNormalizedComponent D := by
  refine ⟨?_,?_,?_,?_⟩
  · have hh := (H.occursIn_rotate_iff D (t-4) t).mpr ht0
    convert hh using 1 <;> ring
  · have hh := (H.occursIn_rotate_iff D (t-4) (t+1)).mpr ht1
    convert hh using 1 <;> ring
  · intro v hv i hi
    have hi' : H.IsVVertex (i+(t-4)) v := by simpa only [rotate_rotate_neg,sub_neg_eq_add] using hi.rotate (-(t-4))
    have he := htypes v hv (i+(t-4)) hi'
    exact (show ∀t i : Fin 7,(i+(t-4)=t ∨ i+(t-4)=t+1) → i=4 ∨ i=5 from by decide) t i he
  · intro i
    rw [H.neighborIndices_rotate_add_iff D (t-4) i,
      two_type_region_neighbor_indices hG hT hmax hD ht0 ht1 htypes]
    exact (show ∀t i : Fin 7,
      (i+(t-4)=t ∨ i+(t-4)=t+1 ∨ i+(t-4)=t-3 ∨ i+(t-4)=t+3 ∨ i+(t-4)=t-2) ↔
      i=0 ∨ i=1 ∨ i=2 ∨ i=4 ∨ i=5 from by decide) t i

/-- The one-type component is reflected precisely when the allowed extra
bag lies on the other side. Both transformations leave its vertices intact. -/
theorem normalize_single_supported_component (H : HeptagramBagSystem G)
    (D : Set V) {t r : Fin 7} (hex : H.OccursIn D t)
    (htypes : ∀v∈D,∀i,H.IsVVertex i v → i=t)
    (hr : r=t-2 ∨ r=t+2)
    (hconf : ∀w : H.carrier,(∃x∈D,G.Adj x w) → TailFourBagSupport t r (H.bag w)) :
    (∃k,(H.rotate k).SingleNormalizedComponent D) ∨
    (∃k,(H.reflect.rotate k).SingleNormalizedComponent D) := by
  rcases hr with hr | hr
  · left
    refine ⟨t-4,?_,?_,?_⟩
    · have hh := (H.occursIn_rotate_iff D (t-4) t).mpr hex
      convert hh using 1 <;> ring
    · intro v hv i hi
      have hi' : H.IsVVertex (i+(t-4)) v := by simpa only [rotate_rotate_neg,sub_neg_eq_add] using hi.rotate (-(t-4))
      have he := htypes v hv (i+(t-4)) hi'
      exact (show ∀t i : Fin 7,i+(t-4)=t → i=4 from by decide) t i he
    · intro w hw
      have hh := hconf w hw
      rw [hr] at hh
      exact (show ∀t i:Fin 7,TailFourBagSupport t (t-2) i →
        i-(t-4)=0 ∨ i-(t-4)=1 ∨ i-(t-4)=2 ∨ i-(t-4)=4 from by decide) t (H.bag w) hh
  · right
    refine ⟨-t-4,?_,?_,?_⟩
    · have hh0 := (H.occursIn_reflect_iff D t).mpr hex
      have hh := (H.reflect.occursIn_rotate_iff D (-t-4) (-t)).mpr hh0
      convert hh using 1 <;> ring
    · intro v hv i hi
      have hi0 : H.reflect.IsVVertex (i+(-t-4)) v := by simpa only [rotate_rotate_neg,sub_neg_eq_add] using hi.rotate (-(-t-4))
      have hi' : H.IsVVertex (-(i+(-t-4))) v := by simpa using hi0.reflect
      have he := htypes v hv (-(i+(-t-4))) hi'
      exact (show ∀t i : Fin 7,-(i+(-t-4))=t → i=4 from by decide) t i he
    · intro w hw
      have hh := hconf w hw
      rw [hr] at hh
      exact (show ∀t i:Fin 7,TailFourBagSupport t (t+2) i →
        -i-(-t-4)=0 ∨ -i-(-t-4)=1 ∨ -i-(-t-4)=2 ∨ -i-(-t-4)=4 from by decide) t (H.bag w) hh

/-- Every actual outside component containing a V-vertex has one of the
two local shapes, after rotation or reflection and rotation. All shape
claims follow from the proved attachment lemmas. -/
theorem normalize_component (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {D : Set V} (hD : ClosedConnectedRegion G (H.carrier ∪ {x | H.IsCompleteVertex x}) D)
    (hV : ∃v∈D,∃t,H.IsVVertex t v) :
    (∃r,(H.rotate r).NormalizedComponentShape D) ∨
    (∃r,(H.reflect.rotate r).NormalizedComponentShape D) := by
  have hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x := by
    intro x hx
    exact ⟨fun hh => hD.outside hx (Or.inl hh),fun hh => hD.outside hx (Or.inr hh)⟩
  have hex : ∃i,H.OccursIn D i := by
    obtain ⟨v,hv,t,ht⟩ := hV
    exact ⟨t,v,hv,ht⟩
  rcases component_type_cases hG hT hmax D hD.connected.preconnected hout hex with
    ⟨t,ht,htypes⟩ | ⟨t,ht0,ht1,htypes⟩
  · obtain ⟨r,hr,hconf⟩ := H.one_type_region_four_bag_support hG hT hmax D
      hD.connected.preconnected hout ht htypes
    rcases H.normalize_single_supported_component D ht htypes hr hconf with
      ⟨k,hk⟩ | ⟨k,hk⟩
    · exact Or.inl ⟨k,Or.inl hk⟩
    · exact Or.inr ⟨k,Or.inl hk⟩
  · exact Or.inl ⟨t-4,Or.inr (H.normalize_two_type_component hG hT hmax hD ht0 ht1 htypes)⟩

end HeptagramBagSystem
end TwoP3
