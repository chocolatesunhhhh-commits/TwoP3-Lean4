import TwoP3Formal.GlobalTypePalette
import TwoP3Formal.Multipartite
import TwoP3Formal.HeptagramNormalization
import TwoP3Formal.ComponentGluing

namespace TwoP3
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

namespace MultipartitePresentation
variable (p : MultipartitePresentation G)

theorem adj_iff {u v : V} : G.Adj u v ↔ p.bag u≠p.bag v := by
  exact iff_of_eq (congrArg (fun J : SimpleGraph V => J.Adj u v) p.graph_eq)

theorem chromatic_number : G.chromaticNumber=p.parts := by
  calc
    G.chromaticNumber=((⊤ : SimpleGraph (Fin p.parts)).comap p.bag).chromaticNumber :=
      congrArg SimpleGraph.chromaticNumber p.graph_eq
    _=p.parts := by rw [chromaticNumber_comap_surjective _ _ p.bag_surjective]; simp

end MultipartitePresentation

namespace HeptagramBagSystem

def completeVertexSet (H : HeptagramBagSystem G) : Set V := {v | H.IsCompleteVertex v}
def coloringCore (H : HeptagramBagSystem G) : Set V := H.carrier ∪ H.completeVertexSet

theorem completeVertex_not_in_carrier (H : HeptagramBagSystem G) {v : V}
    (hv : H.IsCompleteVertex v) : v∉H.carrier :=
  fun hh => G.loopless v (hv ⟨v,hh⟩)

noncomputable def completeVertexMultipartite [Finite V] (H : HeptagramBagSystem G)
    (hfree : ¬Nonempty (forbidden ↪g G)) :
    MultipartitePresentation (G.induce H.completeVertexSet) :=
  multipartite_of_complete_to_antiC7 hfree
    ((SimpleGraph.Embedding.induce H.carrier).comp H.axioms.antiC7Embedding)
    H.completeVertexSet (fun v hv i => hv (H.axioms.antiC7Embedding i))

noncomputable def coreSumColoring (H : HeptagramBagSystem G) (s : Fin 7)
    (p : MultipartitePresentation (G.induce H.completeVertexSet)) :
    (G.induce H.coloringCore).Coloring (Fin 4 ⊕ Fin p.parts) := by
  classical
  let f : H.coloringCore → Fin 4 ⊕ Fin p.parts := fun v =>
    if hv : v.val∈H.carrier then Sum.inl (corePalette (H.bag ⟨v.val,hv⟩-s))
    else Sum.inr (p.bag ⟨v.val,v.property.resolve_left hv⟩)
  refine Coloring.mk f ?_
  intro u v huv he
  by_cases hu : u.val∈H.carrier <;> by_cases hv : v.val∈H.carrier
  · simp only [f,dif_pos hu,dif_pos hv,Sum.inl.injEq] at he
    exact (H.axioms.coreColoring s).valid (v := ⟨u.val,hu⟩) (w := ⟨v.val,hv⟩) huv he
  · simp only [f,dif_pos hu,dif_neg hv] at he
    exact Sum.inl_ne_inr he
  · simp only [f,dif_neg hu,dif_pos hv] at he
    exact Sum.inr_ne_inl he
  · simp only [f,dif_neg hu,dif_neg hv,Sum.inr.injEq] at he
    exact (p.adj_iff (u := ⟨u.val,u.property.resolve_left hu⟩) (v := ⟨v.val,v.property.resolve_left hv⟩)).mp huv he

@[simp] theorem coreSumColoring_core (H : HeptagramBagSystem G) (s : Fin 7)
    (p : MultipartitePresentation (G.induce H.completeVertexSet)) (v : H.carrier) :
    H.coreSumColoring s p ⟨v,Or.inl v.property⟩=Sum.inl (corePalette (H.bag v-s)) := by
  classical
  change (if hv : v.val∈H.carrier then Sum.inl (corePalette (H.bag ⟨v.val,hv⟩-s))
    else Sum.inr (p.bag ⟨v.val,False.elim (hv v.property)⟩))=_
  rw [dif_pos v.property]

@[simp] theorem coreSumColoring_complete (H : HeptagramBagSystem G) (s : Fin 7)
    (p : MultipartitePresentation (G.induce H.completeVertexSet)) (v : H.completeVertexSet) :
    H.coreSumColoring s p ⟨v,Or.inr v.property⟩=Sum.inr (p.bag v) := by
  classical
  change (if hv : v.val∈H.carrier then Sum.inl (corePalette (H.bag ⟨v.val,hv⟩-s))
    else Sum.inr (p.bag ⟨v.val,v.property⟩))=_
  rw [dif_neg (H.completeVertex_not_in_carrier v.property)]

theorem coloringCore_chromatic_number [Finite V] (H : HeptagramBagSystem G)
    (p : MultipartitePresentation (G.induce H.completeVertexSet)) :
    (G.induce H.coloringCore).chromaticNumber=4+p.parts := by
  apply le_antisymm
  · have hc := (H.coreSumColoring 0 p).colorable.chromaticNumber_le
    simpa using hc
  · let e := G.induceHomOfLE (show H.carrier⊆H.coloringCore from fun v hv => Or.inl hv)
    let f := G.induceHomOfLE (show H.completeVertexSet⊆H.coloringCore from fun v hv => Or.inr hv)
    have hcross : ∀a : H.carrier,∀b : H.completeVertexSet,
        (G.induce H.coloringCore).Adj (e a) (f b) := by
      intro a b
      exact (b.property a).symm
    have he := chromaticNumber_add_le_of_join_embedding (joinInto e f hcross)
    simpa only [H.axioms.chromatic_number,p.chromatic_number] using he

/-- One coloring fixed for the entire core, including the distinct colors
on the stable parts of its complete multipartite factor. -/
structure FixedCoreColoring (H : HeptagramBagSystem G) (q : ℕ) where
  rotation : Fin 7
  absent : ∀v,¬H.IsVVertex rotation v
  parts : MultipartitePresentation (G.induce H.completeVertexSet)
  coloring : (G.induce H.coloringCore).Coloring (Fin q)
  bagColor : Fin 7 → Fin q
  partColor : Fin parts.parts → Fin q
  on_core : ∀w : H.carrier,coloring ⟨w,Or.inl w.property⟩=bagColor (H.bag w)
  on_complete : ∀w : H.completeVertexSet,coloring ⟨w,Or.inr w.property⟩=partColor (parts.bag w)
  part_injective : Function.Injective partColor
  palettes_disjoint : ∀i j,bagColor i≠partColor j
  consecutive_distinct : ∀i,bagColor i≠bagColor (i+1) ∧
    bagColor (i+1)≠bagColor (i+2) ∧ bagColor i≠bagColor (i+2)
  occurring_opposite : ∀i,(∃v,H.IsVVertex i v) →
    bagColor i=bagColor (i-3) ∨ bagColor i=bagColor (i+3)

noncomputable def fixedCoreColoring [Finite V] (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (q : ℕ) (hq : (G.induce H.coloringCore).chromaticNumber≤q) :
    FixedCoreColoring H q := by
  classical
  let s := Classical.choose (H.fixed_core_palette hG hT hmax)
  have hs := (Classical.choose_spec (H.fixed_core_palette hG hT hmax)).1
  have hmatch := (Classical.choose_spec (H.fixed_core_palette hG hT hmax)).2
  let p := H.completeVertexMultipartite hG.1
  have hqp : 4+p.parts≤q := by
    have hh := hq
    rw [H.coloringCore_chromatic_number p] at hh
    exact_mod_cast hh
  let e : Fin 4 ⊕ Fin p.parts ↪ Fin q :=
    finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb hqp)
  let f := (G.induce H.coloringCore).recolorOfEmbedding e (H.coreSumColoring s p)
  let b : Fin 7 → Fin q := fun i => e (Sum.inl (corePalette (i-s)))
  let c : Fin p.parts → Fin q := fun j => e (Sum.inr j)
  refine {
    rotation := s
    absent := hs
    parts := p
    coloring := f
    bagColor := b
    partColor := c
    on_core := ?_
    on_complete := ?_
    part_injective := ?_
    palettes_disjoint := ?_
    consecutive_distinct := ?_
    occurring_opposite := ?_ }
  · intro w
    change e (H.coreSumColoring s p ⟨w,Or.inl w.property⟩)=_
    rw [coreSumColoring_core]
  · intro w
    change e (H.coreSumColoring s p ⟨w,Or.inr w.property⟩)=_
    rw [coreSumColoring_complete]
  · intro i j hij
    exact Sum.inr.inj (e.injective hij)
  · intro i j hij
    exact Sum.inl_ne_inr (e.injective hij)
  · intro i
    have hd := corePalette_three_distinct (i-s)
    have hd' : corePalette (i-s)≠corePalette (i+1-s) ∧
        corePalette (i+1-s)≠corePalette (i+2-s) ∧
        corePalette (i-s)≠corePalette (i+2-s) := by
      convert hd using 1 <;> congr 1 <;> ring
    exact ⟨fun he => hd'.1 (Sum.inl.inj (e.injective he)),
      fun he => hd'.2.1 (Sum.inl.inj (e.injective he)),
      fun he => hd'.2.2 (Sum.inl.inj (e.injective he))⟩
  · intro i hi
    rcases hmatch i hi with hm | hm
    · exact Or.inl (congrArg (fun a : Fin 4 => e (Sum.inl a)) hm)
    · exact Or.inr (congrArg (fun a : Fin 4 => e (Sum.inl a)) hm)

noncomputable def fixedCoreColoring_of_colorable [Finite V] (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (q : ℕ) (hq : (G.induce H.coloringCore).Colorable q) : FixedCoreColoring H q :=
  H.fixedCoreColoring hG hT hmax q hq.chromaticNumber_le

namespace FixedCoreColoring
variable {H : HeptagramBagSystem G} {q : ℕ}

/-- Reindexing a component transports its bag names and preserves the
actual global coloring on every core vertex. -/
def rotate (c : FixedCoreColoring H q) (r : Fin 7) : FixedCoreColoring (H.rotate r) q := by
  refine {
    rotation := c.rotation-r
    absent := fun v hv => c.absent v ((H.isVVertex_rotate_iff r c.rotation v).mp hv)
    parts := c.parts
    coloring := c.coloring
    bagColor := fun i => c.bagColor (i+r)
    partColor := c.partColor
    on_core := ?_
    on_complete := c.on_complete
    part_injective := c.part_injective
    palettes_disjoint := fun i j => c.palettes_disjoint (i+r) j
    consecutive_distinct := ?_
    occurring_opposite := ?_ }
  · intro w
    change c.coloring ⟨w,Or.inl w.property⟩=c.bagColor (H.bag w-r+r)
    simpa using c.on_core w
  · intro i
    simpa only [add_assoc,add_left_comm,add_comm] using c.consecutive_distinct (i+r)
  · intro i hi
    have hi' : ∃v,H.IsVVertex (i+r) v := by
      obtain ⟨v,hv⟩ := hi
      have hh := hv.rotate (-r)
      exact ⟨v,by simpa using hh⟩
    simpa only [sub_eq_add_neg,add_assoc,add_left_comm,add_comm]
      using c.occurring_opposite (i+r) hi'

/-- Reflection changes only bag labels, retaining the exact same coloring. -/
def reflect (c : FixedCoreColoring H q) : FixedCoreColoring H.reflect q := by
  refine {
    rotation := -c.rotation
    absent := fun v hv => c.absent v ((H.isVVertex_reflect_iff c.rotation v).mp hv)
    parts := c.parts
    coloring := c.coloring
    bagColor := fun i => c.bagColor (-i)
    partColor := c.partColor
    on_core := ?_
    on_complete := c.on_complete
    part_injective := c.part_injective
    palettes_disjoint := fun i j => c.palettes_disjoint (-i) j
    consecutive_distinct := ?_
    occurring_opposite := ?_ }
  · intro w
    change c.coloring ⟨w,Or.inl w.property⟩=c.bagColor (- -H.bag w)
    simpa using c.on_core w
  · intro i
    have h0 : -i-2=-(i+2) := by ring
    have h1 : -i-2+1=-(i+1) := by ring
    have h2 : -i-2+2=-i := by ring
    have hd := c.consecutive_distinct (-i-2)
    rw [h2,h1,h0] at hd
    exact ⟨Ne.symm hd.2.1,Ne.symm hd.1,Ne.symm hd.2.2⟩
  · intro i hi
    have hi' : ∃v,H.IsVVertex (-i) v := by
      obtain ⟨v,hv⟩ := hi
      exact ⟨v,by simpa using hv.reflect⟩
    rcases c.occurring_opposite (-i) hi' with hh | hh
    · right
      exact hh.trans (congrArg c.bagColor (by ring))
    · left
      exact hh.trans (congrArg c.bagColor (by ring))

@[simp] theorem rotate_coloring (c : FixedCoreColoring H q) (r : Fin 7) :
    (c.rotate r).coloring=c.coloring := rfl

@[simp] theorem reflect_coloring (c : FixedCoreColoring H q) :
    c.reflect.coloring=c.coloring := rfl

@[simp] theorem rotate_bagColor (c : FixedCoreColoring H q) (r i : Fin 7) :
    (c.rotate r).bagColor i=c.bagColor (i+r) := rfl

@[simp] theorem reflect_bagColor (c : FixedCoreColoring H q) (i : Fin 7) :
    c.reflect.bagColor i=c.bagColor (-i) := rfl

end FixedCoreColoring

/-- The palette size from one fixed component and its complement is always
large enough for the same fixed coloring of the whole core. -/
noncomputable def fixedCoreColoring_for_component [Finite V] (H : HeptagramBagSystem G)
    (hG : Admissible G) (hT : ¬Nonempty (T11 ↪g G)) (hmax : H.IsMaximal)
    (d : OutsideComponent G H.coloringCore) :
    FixedCoreColoring H (componentPaletteSize G H.coloringCore d) := by
  classical
  have hc : (G.induce (outsidePart G H.coloringCore d)ᶜ).Colorable
      (componentPaletteSize G H.coloringCore d) :=
    SimpleGraph.Colorable.mono (le_max_right _ _)
      (G.induce (outsidePart G H.coloringCore d)ᶜ).colorable_chromaticNumber_of_fintype
  have hsub : H.coloringCore⊆(outsidePart G H.coloringCore d)ᶜ := by
    intro v hv hd
    exact outsidePart_not_mem_core hd hv
  exact H.fixedCoreColoring_of_colorable hG hT hmax _
    (hc.of_embedding (G.induceHomOfLE hsub))

end HeptagramBagSystem
end TwoP3
