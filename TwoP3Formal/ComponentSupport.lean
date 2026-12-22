import TwoP3Formal.ComponentTypes
import TwoP3Formal.ComponentTypeNeighborhoods
import TwoP3Formal.AdjacentTypeRegions

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace HeptagramBagSystem
variable {H : HeptagramBagSystem G}

theorem IsVVertex.misses_forward_extra_of_consecutive
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {t : Fin 7} {u v : V} (hu : H.IsVVertex t u) (hv : H.IsVVertex (t+1) v)
    (w : H.carrier) (hw : H.bag w=t+2) : ¬G.Adj u w := by
  obtain ⟨a,p,hp⟩ := hu
  obtain ⟨b,q,hq⟩ := hv
  exact hp.misses_forward_extra hq hG hT hmax
    (hp.consecutive_adjacent hq hG.2 (H.noVConfinement hG hT hmax)
      (H.nonVNearPathObstruction hG hT hmax)) w hw

theorem IsVVertex.misses_backward_extra_of_consecutive
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {t : Fin 7} {u v : V} (hu : H.IsVVertex t u) (hv : H.IsVVertex (t+1) v)
    (w : H.carrier) (hw : H.bag w=t-1) : ¬G.Adj v w := by
  have hu' : H.reflect.IsVVertex (-(t+1)+1) u := by
    convert hu.reflect using 1 <;> ring
  exact IsVVertex.misses_forward_extra_of_consecutive (H := H.reflect) hG hT hmax hv.reflect hu' w
    (by change -H.bag w=-(t+1)+2; rw [hw]; ring)

theorem no_nonV_region_backward_extra
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {t : Fin 7} {u v : V} (hu : H.IsVVertex t u) (hv : H.IsVVertex (t+1) v)
    {X : Set V} (hX : (G.induce X).Connected)
    (hXV : ∀x∈X,x∉H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀j,¬H.IsVVertex j x)
    (hvX : ∃x∈X,G.Adj v x) (w : H.carrier) (hw : H.bag w=t-1)
    (hwX : ∃x∈X,G.Adj x w) : False := by
  have hu' : H.reflect.IsVVertex (-(t+1)+1) u := by
    convert hu.reflect using 1 <;> ring
  have hXV' : ∀x∈X,x∉H.reflect.carrier ∧ ¬H.reflect.IsCompleteVertex x ∧
      ∀j,¬H.reflect.IsVVertex j x := by
    intro x hx
    exact (show H.ObstructionInternal x from hXV x hx).reflect
  exact no_nonV_region_forward_extra hv.reflect hu' hG hT hmax
    (H.reflect.noVConfinement hG hT hmax) (H.reflect.nonVNearPathObstruction hG hT hmax)
    hX hXV' hvX w (by change -H.bag w=-(t+1)+2; rw [hw]; ring) hwX

/-- A connected one-type outside region misses the two near bags. -/
theorem one_type_region_misses_near
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x)
    {t : Fin 7} (hex : H.OccursIn D t)
    (htypes : ∀v∈D,∀i,H.IsVVertex i v → i=t)
    (w : H.carrier) (hw : H.bag w=t-1 ∨ H.bag w=t+1) :
    ∀x∈D,¬G.Adj x w := by
  classical
  intro x hx
  by_cases hxV : ∃i,H.IsVVertex i x
  · obtain ⟨i,hi⟩ := hxV
    have ht : H.IsVVertex t x := htypes x hx i hi ▸ hi
    exact ht.miss_near w hw
  · obtain ⟨v0,hv0,hv0t⟩ := hex
    obtain ⟨X,hX,hXV,hxX,v,hvD,⟨j,hvj⟩,hvX⟩ :=
      H.nonV_region_with_V_neighbor D hD hout ⟨v0,hv0,t,hv0t⟩ hx
        (fun i hi => hxV ⟨i,hi⟩)
    have hvt : H.IsVVertex t v := htypes v hvD j hvj ▸ hvj
    exact H.nonV_region_misses_near (H.nonVNearPathObstruction hG hT hmax)
      hX (fun z hz => (hXV z hz).2) hvt hvX x hxX w hw

/-- A connected region with both consecutive types misses exactly the
two outer bag positions needed in the component argument. -/
theorem two_type_region_misses_outer
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x)
    {t : Fin 7} (hex0 : H.OccursIn D t) (hex1 : H.OccursIn D (t+1))
    (htypes : ∀v∈D,∀i,H.IsVVertex i v → i=t ∨ i=t+1)
    (w : H.carrier) (hw : H.bag w=t-1 ∨ H.bag w=t+2) :
    ∀x∈D,¬G.Adj x w := by
  classical
  obtain ⟨u0,hu0D,hu0⟩ := hex0
  obtain ⟨u1,hu1D,hu1⟩ := hex1
  intro x hx
  by_cases hxV : ∃i,H.IsVVertex i x
  · obtain ⟨i,hi⟩ := hxV
    rcases htypes x hx i hi with he | he
    · have ht : H.IsVVertex t x := he ▸ hi
      rcases hw with hw | hw
      · exact ht.miss_near w (Or.inl hw)
      · exact ht.misses_forward_extra_of_consecutive hG hT hmax hu1 w hw
    · have ht : H.IsVVertex (t+1) x := he ▸ hi
      rcases hw with hw | hw
      · exact hu0.misses_backward_extra_of_consecutive hG hT hmax ht w hw
      · exact ht.miss_near w (Or.inr (by rw [hw]; ring))
  · obtain ⟨X,hX,hXV,hxX,v,hvD,⟨j,hvj⟩,hvX⟩ :=
      H.nonV_region_with_V_neighbor D hD hout ⟨u0,hu0D,t,hu0⟩ hx
        (fun i hi => hxV ⟨i,hi⟩)
    have hXV0 := fun z hz => (hXV z hz).2
    rcases htypes v hvD j hvj with he | he
    · have hvt : H.IsVVertex t v := he ▸ hvj
      rcases hw with hw | hw
      · exact H.nonV_region_misses_near (H.nonVNearPathObstruction hG hT hmax)
          hX hXV0 hvt hvX x hxX w (Or.inl hw)
      · intro hxw
        exact no_nonV_region_forward_extra hvt hu1 hG hT hmax (H.noVConfinement hG hT hmax)
          (H.nonVNearPathObstruction hG hT hmax) hX hXV0 hvX w hw ⟨x,hxX,hxw⟩
    · have hvt : H.IsVVertex (t+1) v := he ▸ hvj
      rcases hw with hw | hw
      · intro hxw
        exact no_nonV_region_backward_extra hG hT hmax hu0 hvt hX hXV0 hvX w hw ⟨x,hxX,hxw⟩
      · exact H.nonV_region_misses_near (H.nonVNearPathObstruction hG hT hmax)
          hX hXV0 hvt hvX x hxX w (Or.inr (by rw [hw]; ring))

/-- A tail starting in a whole outside component remains in that component. -/
theorem IsTail.support_in_closed_region {D : Set V}
    (hD : ClosedConnectedRegion G (H.carrier ∪ {x | H.IsCompleteVertex x}) D)
    {t : Fin 7} {u v : V} {p : G.Walk u v} (hp : H.IsTail t p) (hu : u∈D) :
    ∀z∈p.support,z∈D := by
  have hall : ∀k,k≤p.length → p.getVert k∈D := by
    intro k
    induction k with
    | zero => intro _; simpa using hu
    | succ k ih =>
      intro hkl
      apply hD.closed (ih (by omega))
      · intro hh
        exact hh.elim (hp.outside (k+1) hkl) (hp.vertex_not_complete (k+1) hkl)
      · exact p.adj_getVert_succ (by omega)
  intro z hz
  obtain ⟨k,hkz,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  exact hkz ▸ hall k hkl

theorem IsVVertex.central_bag_occupied_in_region {D : Set V}
    (hD : ClosedConnectedRegion G (H.carrier ∪ {x | H.IsCompleteVertex x}) D)
    {t : Fin 7} {u : V} (hu : H.IsVVertex t u) (huD : u∈D) :
    t∈H.neighborIndices D := by
  obtain ⟨v,p,hp⟩ := hu
  obtain ⟨w,hw,hvw⟩ := hp.last_central
  exact (H.mem_neighborIndices D t).mpr ⟨w,hw,v,hp.support_in_closed_region hD huD v p.end_mem_support,hvw⟩

theorem IsVVertex.opposite_bags_occupied_in_region {D : Set V}
    {t : Fin 7} {u : V} (hu : H.IsVVertex t u) (huD : u∈D) :
    t-3∈H.neighborIndices D ∧ t+3∈H.neighborIndices D := by
  obtain ⟨v,p,hp⟩ := hu
  constructor
  · obtain ⟨w,hw,huw⟩ := hp.first_minus
    exact (H.mem_neighborIndices D (t-3)).mpr ⟨w,hw,u,huD,huw⟩
  · obtain ⟨w,hw,huw⟩ := hp.first_plus
    exact (H.mem_neighborIndices D (t+3)).mpr ⟨w,hw,u,huD,huw⟩

theorem one_type_region_support
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x)
    {t : Fin 7} (hex : H.OccursIn D t)
    (htypes : ∀v∈D,∀i,H.IsVVertex i v → i=t)
    (w : H.carrier) (hwD : ∃x∈D,G.Adj x w) :
    H.bag w=t ∨ H.bag w=t-3 ∨ H.bag w=t+3 ∨ H.bag w=t-2 ∨ H.bag w=t+2 := by
  obtain ⟨x,hx,hxw⟩ := hwD
  have hm : H.bag w≠t-1 ∧ H.bag w≠t+1 :=
    ⟨fun hh => one_type_region_misses_near hG hT hmax D hD hout hex htypes w (Or.inl hh) x hx hxw,
     fun hh => one_type_region_misses_near hG hT hmax D hD hout hex htypes w (Or.inr hh) x hx hxw⟩
  exact (show ∀t i:Fin 7,i≠t-1 → i≠t+1 →
    i=t ∨ i=t-3 ∨ i=t+3 ∨ i=t-2 ∨ i=t+2 from by decide) t (H.bag w) hm.1 hm.2

theorem two_type_region_support
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x)
    {t : Fin 7} (hex0 : H.OccursIn D t) (hex1 : H.OccursIn D (t+1))
    (htypes : ∀v∈D,∀i,H.IsVVertex i v → i=t ∨ i=t+1)
    (w : H.carrier) (hwD : ∃x∈D,G.Adj x w) :
    H.bag w=t ∨ H.bag w=t+1 ∨ H.bag w=t-3 ∨ H.bag w=t+3 ∨ H.bag w=t-2 := by
  obtain ⟨x,hx,hxw⟩ := hwD
  have hm : H.bag w≠t-1 ∧ H.bag w≠t+2 :=
    ⟨fun hh => two_type_region_misses_outer hG hT hmax D hD hout hex0 hex1 htypes w (Or.inl hh) x hx hxw,
     fun hh => two_type_region_misses_outer hG hT hmax D hD hout hex0 hex1 htypes w (Or.inr hh) x hx hxw⟩
  exact (show ∀t i:Fin 7,i≠t-1 → i≠t+2 →
    i=t ∨ i=t+1 ∨ i=t-3 ∨ i=t+3 ∨ i=t-2 from by decide) t (H.bag w) hm.1 hm.2

theorem two_type_region_neighbor_indices
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    {D : Set V} (hD : ClosedConnectedRegion G (H.carrier ∪ {x | H.IsCompleteVertex x}) D)
    {t : Fin 7} (hex0 : H.OccursIn D t) (hex1 : H.OccursIn D (t+1))
    (htypes : ∀v∈D,∀i,H.IsVVertex i v → i=t ∨ i=t+1) :
    ∀i,i∈H.neighborIndices D ↔ i=t ∨ i=t+1 ∨ i=t-3 ∨ i=t+3 ∨ i=t-2 := by
  have hout : ∀x∈D,x∉H.carrier ∧ ¬H.IsCompleteVertex x := by
    intro x hx
    exact ⟨fun hh => hD.outside hx (Or.inl hh),fun hh => hD.outside hx (Or.inr hh)⟩
  intro i
  constructor
  · intro hi
    obtain ⟨w,hw,x,hx,hxw⟩ := (H.mem_neighborIndices D i).mp hi
    simpa only [hw] using two_type_region_support hG hT hmax D hD.connected.preconnected
      hout hex0 hex1 htypes w ⟨x,hx,hxw⟩
  · intro hi
    obtain ⟨u,huD,hu⟩ := hex0
    obtain ⟨v,hvD,hv⟩ := hex1
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hu.central_bag_occupied_in_region hD huD
    · exact hv.central_bag_occupied_in_region hD hvD
    · exact (hu.opposite_bags_occupied_in_region huD).1
    · exact (hu.opposite_bags_occupied_in_region huD).2
    · have hh := (hv.opposite_bags_occupied_in_region hvD).1
      convert hh using 1 <;> ring

end HeptagramBagSystem
end TwoP3
