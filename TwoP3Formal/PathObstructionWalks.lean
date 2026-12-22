import TwoP3Formal.UniqueTail
import TwoP3Formal.HeptagramSystems
import TwoP3Formal.NoTailPathParity

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem walk_getVert_take {u v : V} (p : G.Walk u v) (n i : ℕ) (hi : i≤n) :
    (p.take n).getVert i=p.getVert i := by
  induction p generalizing n i with
  | nil => cases n <;> simp [SimpleGraph.Walk.take,SimpleGraph.Walk.drop]
  | cons he p ih =>
    cases n with
    | zero =>
      have hi0 : i=0 := by omega
      subst i
      rfl
    | succ n =>
      cases i with
      | zero => rfl
      | succ i => simpa only [SimpleGraph.Walk.take,SimpleGraph.Walk.getVert_cons_succ]
          using ih n i (by omega)

theorem walk_getVert_drop {u v : V} (p : G.Walk u v) (n i : ℕ) :
    (p.drop n).getVert i=p.getVert (n+i) := by
  induction p generalizing n i with
  | nil => cases n <;> simp [SimpleGraph.Walk.take,SimpleGraph.Walk.drop]
  | cons he p ih =>
    cases n with
    | zero => simp [SimpleGraph.Walk.drop]
    | succ n => simpa only [SimpleGraph.Walk.drop,Nat.succ_add,
        SimpleGraph.Walk.getVert_cons_succ] using ih n i

theorem InducedWalk.take {u v : V} {p : G.Walk u v} (hp : InducedWalk p) (n : ℕ) :
    InducedWalk (p.take n) := by
  refine ⟨(SimpleGraph.Walk.IsPath.getVert_injOn_iff _).mp ?_,?_⟩
  · intro i hi j hj he
    simp only [Set.mem_setOf_eq,walk_length_take] at hi hj
    rw [walk_getVert_take p n i (by omega),walk_getVert_take p n j (by omega)] at he
    exact hp.1.getVert_injOn (show i≤p.length by omega) (show j≤p.length by omega) he
  · intro i j hi hj he
    rw [walk_length_take] at hi hj
    rw [walk_getVert_take p n i (by omega),walk_getVert_take p n j (by omega)] at he
    exact hp.2 i j (by omega) (by omega) he

theorem InducedWalk.drop {u v : V} {p : G.Walk u v} (hp : InducedWalk p)
    (n : ℕ) (hn : n≤p.length) : InducedWalk (p.drop n) := by
  refine ⟨(SimpleGraph.Walk.IsPath.getVert_injOn_iff _).mp ?_,?_⟩
  · intro i hi j hj he
    simp only [Set.mem_setOf_eq,walk_length_drop] at hi hj
    rw [walk_getVert_drop,walk_getVert_drop] at he
    have hh := hp.1.getVert_injOn (show n+i≤p.length by omega)
      (show n+j≤p.length by omega) he
    omega
  · intro i j hi hj he
    rw [walk_length_drop] at hi hj
    rw [walk_getVert_drop,walk_getVert_drop] at he
    have hh := hp.2 (n+i) (n+j) (by omega) (by omega) he
    omega

def pathInterior {u v : V} (p : G.Walk u v) : Set V :=
  {x | ∃k,0<k ∧ k<p.length ∧ p.getVert k=x}

theorem pathInterior_connected {u v : V} (p : G.Walk u v) (hn : 2≤p.length) :
    (G.induce (pathInterior p)).Connected := by
  let q := (p.drop 1).take (p.length-2)
  have hq : {x | x∈q.support}=pathInterior p := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
      have hk : k≤p.length-2 := by
        simp only [q,walk_length_take,walk_length_drop] at hkl
        omega
      refine ⟨1+k,by omega,by omega,?_⟩
      simpa only [q,walk_getVert_take _ _ _ hk,walk_getVert_drop] using hkx
    · rintro ⟨k,hk0,hkl,hkx⟩
      apply SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr
      refine ⟨k-1,?_,?_⟩
      · rw [show q.getVert (k-1)=p.getVert (1+(k-1)) by
          simp only [q,walk_getVert_take _ _ _ (show k-1≤p.length-2 by omega),walk_getVert_drop]]
        simpa [show 1+(k-1)=k by omega] using hkx
      · simp only [q,walk_length_take,walk_length_drop]
        omega
  rw [←hq]
  exact q.connected_induce_support

namespace HeptagramBagSystem

def ObstructionInternal (H : HeptagramBagSystem G) (x : V) : Prop :=
  x∉H.carrier ∧ ¬H.IsCompleteVertex x ∧ ∀j,¬H.IsVVertex j x

/-- The exact hypotheses of the corrected specified-tail path lemma. -/
structure PathObstructionData (H : HeptagramBagSystem G) (t : Fin 7)
    {u v : V} (p : G.Walk u v) : Prop where
  induced : InducedWalk p
  first_type : H.IsVVertex t u
  internal : ∀k,0<k → k<p.length → H.ObstructionInternal (p.getVert k)
  last_outside : v∉H.carrier
  last_noncomplete : ¬H.IsCompleteVertex v
  last_near : H.MeetsBag v (t-1) ∨ H.MeetsBag v (t+1)
  last_notYminus : ¬IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) (t-1)
  last_notYplus : ¬IsYAttachment (G.induce H.carrier) H.bag (fun w => G.Adj v w) (t+1)

namespace PathObstructionData
variable {H : HeptagramBagSystem G} {t : Fin 7} {u v : V} {p : G.Walk u v}

def IsMinimal (hp : H.PathObstructionData t p) : Prop :=
  ∀{s : Fin 7} {a b : V} (q : G.Walk a b), H.PathObstructionData s q → p.length≤q.length

theorem first_outside (hp : H.PathObstructionData t p) : u∉H.carrier := by
  obtain ⟨v,q,hq⟩ := hp.first_type
  exact hq.first_outside

theorem first_noncomplete (hp : H.PathObstructionData t p) : ¬H.IsCompleteVertex u := by
  obtain ⟨v,q,hq⟩ := hp.first_type
  exact hq.first_not_complete

theorem first_misses_near (hp : H.PathObstructionData t p)
    (w : H.carrier) (hw : H.bag w=t-1 ∨ H.bag w=t+1) : ¬G.Adj u w := by
  obtain ⟨v,q,hq⟩ := hp.first_type
  simpa only [SimpleGraph.Walk.getVert_zero] using hq.miss_near 0 (Nat.zero_le _) w hw

theorem positive (hp : H.PathObstructionData t p) : 0<p.length := by
  by_contra hn
  have he : u=v := p.eq_of_length_eq_zero (by omega)
  rcases hp.last_near with ⟨w,hw,hvw⟩ | ⟨w,hw,hvw⟩
  · exact hp.first_misses_near w (Or.inl hw) (he.symm ▸ hvw)
  · exact hp.first_misses_near w (Or.inr hw) (he.symm ▸ hvw)

theorem outside (hp : H.PathObstructionData t p) (k : ℕ) (hk : k≤p.length) :
    p.getVert k∉H.carrier := by
  by_cases hk0 : k=0
  · subst k
    simpa using hp.first_outside
  by_cases hkl : k=p.length
  · subst k
    simpa using hp.last_outside
  exact (hp.internal k (by omega) (by omega)).1

theorem noncomplete (hp : H.PathObstructionData t p) (k : ℕ) (hk : k≤p.length) :
    ¬H.IsCompleteVertex (p.getVert k) := by
  by_cases hk0 : k=0
  · subst k
    simpa using hp.first_noncomplete
  by_cases hkl : k=p.length
  · subst k
    simpa using hp.last_noncomplete
  exact (hp.internal k (by omega) (by omega)).2.1

theorem core_not_support (hp : H.PathObstructionData t p) (w : H.carrier) :
    w.val∉p.support := by
  intro hw
  obtain ⟨k,hkx,hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
  exact hp.outside k hkl (hkx.symm ▸ w.property)

theorem prefix_of_near (hp : H.PathObstructionData t p)
    (k : ℕ) (hk0 : 0<k) (hkl : k<p.length)
    (hn : H.MeetsBag (p.getVert k) (t-1) ∨ H.MeetsBag (p.getVert k) (t+1)) :
    H.PathObstructionData t (p.take k) := by
  refine {
    induced := hp.induced.take k
    first_type := hp.first_type
    internal := ?_
    last_outside := (hp.internal k hk0 hkl).1
    last_noncomplete := (hp.internal k hk0 hkl).2.1
    last_near := hn
    last_notYminus := ?_
    last_notYplus := ?_ }
  · intro i hi0 hil
    rw [walk_length_take,Nat.min_eq_left hkl.le] at hil
    rw [walk_getVert_take _ _ _ hil.le]
    exact hp.internal i hi0 (by omega)
  · intro hy
    exact (hp.internal k hk0 hkl).2.2 (t-1)
      (H.isVVertex_of_Y _ (hp.internal k hk0 hkl).1 _ hy)
  · intro hy
    exact (hp.internal k hk0 hkl).2.2 (t+1)
      (H.isVVertex_of_Y _ (hp.internal k hk0 hkl).1 _ hy)

theorem earlier_misses_near (hp : H.PathObstructionData t p) (hmin : hp.IsMinimal)
    (k : ℕ) (hk : k<p.length) (w : H.carrier)
    (hw : H.bag w=t-1 ∨ H.bag w=t+1) : ¬G.Adj (p.getVert k) w := by
  by_cases hk0 : k=0
  · subst k
    simpa only [SimpleGraph.Walk.getVert_zero] using hp.first_misses_near w hw
  intro he
  have hn : H.MeetsBag (p.getVert k) (t-1) ∨ H.MeetsBag (p.getVert k) (t+1) := by
    rcases hw with hw | hw
    · exact Or.inl ⟨w,hw,he⟩
    · exact Or.inr ⟨w,hw,he⟩
  have hh := hmin (p.take k) (hp.prefix_of_near k (by omega) hk hn)
  rw [walk_length_take,Nat.min_eq_left hk.le] at hh
  omega

theorem exists_minimal (hp : H.PathObstructionData t p) :
    ∃(s : Fin 7) (a b : V) (q : G.Walk a b) (hq : H.PathObstructionData s q), hq.IsMinimal := by
  classical
  let BadLength (n : ℕ) : Prop :=
    ∃(s : Fin 7) (a b : V) (q : G.Walk a b), H.PathObstructionData s q ∧ q.length=n
  have hex : ∃n,BadLength n := ⟨p.length,t,u,v,p,hp,rfl⟩
  obtain ⟨s,a,b,q,hq,hql⟩ := Nat.find_spec hex
  refine ⟨s,a,b,q,hq,?_⟩
  intro r c d z hz
  rw [hql]
  exact Nat.find_min' hex ⟨r,c,d,z,hz,rfl⟩

end PathObstructionData
end HeptagramBagSystem
end TwoP3
