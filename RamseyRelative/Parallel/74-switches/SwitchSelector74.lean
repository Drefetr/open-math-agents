import SwitchCovers74

/-! Static data on the old labels of one copy. Only the marker and
assignment values on the core and the pattern fibre respectively matter. -/
namespace Price58.R6.Switches
open Finset Sum
open scoped Classical
noncomputable section

variable {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
  {Q : Graph (M ⊕ Fin 3)} (K : Input Q T)

def old : Graph (M ⊕ Y K) where
  adj
    | inl x, inl y => Q.oldPart.adj x y
    | inr u, inr v => (graph K).adj u v
    | inl x, inr u | inr u, inl x => contact K u (inl x)
  symm := by
    rintro (x|u) (y|v) e
    · exact Q.oldPart.symm e
    · exact e
    · exact e
    · exact (graph K).symm e
  loop := by
    rintro (x|u)
    · exact Q.oldPart.loop x
    · exact (graph K).loop u

def liftSet (B : Finset (Y K)) : Finset (M ⊕ Y K) := (∅ : Finset M).disjSum B

private theorem subset (B : Finset (Y K)) : liftSet K B ⊆ liftSet K univ :=
  disjSum_mono (Subset.refl _) (subset_univ _)

private theorem free {B : Finset (Y K)} (h : (graph K).Free B) : (old K).Free (liftSet K B) := by
  rintro (x|u) hu (y|v) hv <;> simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at hu hv
  exact h _ hu _ hv

private def code : M ⊕ Fin 3 → (M ⊕ Y K) ⊕ Fin 3 := Sum.map inl id

def mark : (M ⊕ Y K) ⊕ Fin 3 → M ⊕ Y K
  | inl (inl x) => inr (inl (K.marker (inl x)))
  | inl (inr _) => inr (inl (K.marker (inr 0)))
  | inr a => inr (inl (K.marker (inr a)))

private theorem mark_code (x : M ⊕ Fin 3) :
    mark K (code K x) = inr (inl (K.marker x)) := by cases x <;> rfl

private def allocation : M ⊕ Y K → (M ⊕ Y K) ⊕ Fin 3
  | inl _ => inr 0
  | inr y => code K (assign K y)

private theorem spec {x : M ⊕ Fin 3} {v : M ⊕ Y K} (h : code K x = inl v) :
    ∃ t, x = inl t ∧ v = inl t := by
  rcases x with t|a
  · exact ⟨t,rfl,(inl.inj h).symm⟩
  · cases h

private theorem once (p : Pat K) (u : Y K) (hu : u ∈ points K p) (x : M)
    (e : assign K u = inl x) : u = inr (inr (inl ⟨p,inl (inl x)⟩)) := by
  obtain ⟨⟨q,v⟩,h,rfl⟩ := of_points K p u hu
  change q = p at h
  subst q
  rcases v with w|j
  · change w = inl x at e
    subst w
    rfl
  · cases e

private theorem sees_one (p : Pat K) (z : Y K) (hz : z ∈ points K p)
    (i : ℕ) (out : i ∉ p.val) (u : Y K) (hu : u ∈ one K i) : (graph K).adj z u := by
  obtain ⟨w,hw,rfl⟩ := of_points K p z hz
  rw [mem_one] at hu
  rcases u with t|e|v|s <;> simp only [onShore] at hu
  change s.1.2 ≠ bit w.1.val s.1.1.val
  rw [hu.1,hu.2,hw]
  simp [bit,out]

private theorem sees_group (p : Pat K) (z : Y K) (hz : z ∈ points K p)
    (u : Y K) (hu : u ∈ group K (first K p)) (ne : u ≠ inl (K.marker (assign K z))) :
    (graph K).adj z u := by
  obtain ⟨w,hw,rfl⟩ := of_points K p z hz
  rw [mem_group,← hw] at hu
  rcases u with t|e|v|s <;> simp only [inGroup] at hu
  · exact ⟨hu,fun eq => ne (congrArg inl eq)⟩
  · exact hu

/-- The full ProperPattern data, with all nonroot equalities restricted
to the actual pattern points. -/
def pattern (p : Pat K) :
    ProperPattern (old K) (univ.disjSum ∅) (liftSet K univ) (k K) K.O p.val K.last
      (fun i => liftSet K (zero K i)) (fun i => liftSet K (one K i))
      (fun i => liftSet K (group K i)) (mark K) where
  first := first K p
  valid := valid K p
  omitted := omitted K p
  last_only := last_only K p
  B := liftSet K (proper K p)
  Z := liftSet K (points K p)
  assign := allocation K
  subset := subset K _
  pattern := disjSum_mono (Subset.refl _) (points_subset K p)
  size := by simp [liftSet, proper_size]
  free := free K (proper_free K p)
  avoids := by
    refine disjoint_left.mpr ?_
    rintro (x|u) h g <;> simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at h g
    exact disjoint_left.mp (proper_avoids K p) h g
  shape := by
    rintro (x|u) hu <;> simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at hu ⊢
    exact proper_shape K p u hu
  sees_one := by
    rintro (x|u) hu i _ out (y|v) hv <;>
      simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at hu hv
    exact sees_one K p u hu i out v hv
  sees_group := by
    rintro (x|u) hu (y|v) hv ne <;>
      simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at hu hv
    rw [allocation,mark_code] at ne
    exact sees_group K p u hu v hv (fun eq => ne (congrArg inr eq))
  distinct := by
    rintro (x|u) hu (y|v) hv eq <;>
      simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at hu hv
    simp only [allocation,mark_code] at eq ⊢
    exact congrArg (code K) (K.marker.injective (inl.inj (inr.inj eq)))
  nonroot := by
    rintro (x|u) hu v h <;> simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at hu
    obtain ⟨t,e,rfl⟩ := spec K (x := assign K u) h
    obtain ⟨w,_,rfl⟩ := of_points K p u hu
    exact ⟨inl_mem_disjSum.mpr (mem_univ _),e⟩
  once := by
    rintro (x|u) hu (y|v) hv w a d <;>
      simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at hu hv
    obtain ⟨t,e,rfl⟩ := spec K (x := assign K u) a
    obtain ⟨r,f,g⟩ := spec K (x := assign K v) d
    have tr : t = r := inl.inj g
    subst r
    rw [once K p u hu t e,once K p v hv t f]
  core_edges := by
    rintro (x|u) hu (y|v) hv e <;>
      simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at hu hv
    rcases proper_core K p u hu (inl y) e with m|⟨z,h⟩
    · exact Or.inl (congrArg inr m)
    · exact Or.inr ⟨inr_mem_disjSum.mpr z,congrArg (code K) h⟩

private theorem switches (i : ℕ) (x : Y K) (hx : x ∈ zero K i)
    (y : Y K) (hy : y ∈ group K i ∪ one K i) : (graph K).adj x y := by
  rw [mem_zero] at hx
  rcases x with t|e|z|s <;> simp only [onShore] at hx
  rw [mem_union,mem_group,mem_one] at hy
  rcases y with u|d|w|r <;> simp only [inGroup,onShore,or_false,false_or] at hy
  · exact ⟨hx.1.symm ▸ hy,hx.2⟩
  · exact ⟨hy.trans hx.1.symm,hx.2⟩
  · exact ⟨hx.1.trans hy.1.symm,fun h => Bool.false_ne_true (hx.2.symm.trans (h.trans hy.2))⟩

def localRim (a : Fin 3) : M ⊕ Y K → M ⊕ Y K → Prop
  | inl x, inl y => Walk.rim Q a x y
  | _, _ => False

def localLink (x y : M ⊕ Y K) := ∃ a, localRim K a x y

private theorem size_add (B : Finset (Y K)) (A : Finset M) :
    (liftSet K B ∪ A.map .inl).card = B.card + A.card := by
  have dis : Disjoint (liftSet K B) (A.map .inl) := by
    refine disjoint_left.mpr ?_
    intro z h h'
    obtain ⟨x,_,rfl⟩ := mem_map.mp h'
    exact notMem_empty x (inl_mem_disjSum.mp h)
  rw [card_union_of_disjoint dis,card_map,liftSet,card_disjSum,card_empty,zero_add]

/-- A selector on the old labels. The rim hypothesis always refers to the
original core, independently of the side used for the response. -/
def selector : SelectorData (old K) (univ.disjSum ∅) (liftSet K univ)
    (localLink K) (k K) (localRim K) where
  separate := by
    refine disjoint_left.mpr ?_
    rintro (x|u) h g <;> simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at h g
  O := K.O
  last := K.last
  zero := fun i => liftSet K (zero K i)
  one := fun i => liftSet K (one K i)
  group := fun i => liftSet K (group K i)
  marker := mark K
  grouped i _ a h := K.grouped i a ((mem_group K i _).mp (inr_mem_disjSum.mp h))
  private_points i _ := union_subset (subset K _) (union_subset (subset K _) (subset K _))
  switches := by
    rintro i _ (x|u) hu (y|v) hv <;>
      simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,mem_union,notMem_empty,or_false] at hu hv
    exact switches K i u hu v (mem_union.mpr hv)
  proper P hp := pattern K ⟨P,hp⟩
  links := by
    rintro a (x|u) (y|v) h <;> simp only [localRim] at h
    exact ⟨⟨a,h⟩,inl_mem_disjSum.mpr (mem_univ _),inl_mem_disjSum.mpr (mem_univ _)⟩
  leaf := by
    rintro a (x|u) (y|v) r <;> simp only [localRim] at r
    have tri : Leaves.IsTri Q {inr a,inl x,inl y} := ⟨_,_,_,r.1,r.2.1,r.2.2,rfl⟩
    obtain ⟨B,sz,fr,no,cov⟩ := full_witness K _ tri
    refine ⟨liftSet K B,subset K B,?_,free K fr,?_,?_,?_⟩
    · have ne : x ≠ y := fun eq => Q.oldPart.loop y (eq ▸ r.2.2)
      have e := size_add K B {x,y}
      rw [card_pair ne,sz,map_insert,map_singleton] at e
      exact e
    · rintro (t|z) hz <;> simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at hz
      exact ⟨no (inl x) (by simp) z hz,no (inl y) (by simp) z hz⟩
    · intro h
      exact no (inr a) (by simp) (inl (K.marker (inr a))) (inr_mem_disjSum.mp h) rfl
    · rintro (t|z) hz <;> simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty,mem_union] at hz ⊢
      simpa only [mem_union] using cov z hz

/-- Restore three old labels. No conclusion about the edges among the
restored labels is needed or imposed by the leaf condition. -/
theorem triangle (x y z : M) (xy : Q.oldPart.adj x y) (xz : Q.oldPart.adj x z)
    (yz : Q.oldPart.adj y z) :
    ∃ B ⊆ liftSet K univ, (B ∪ {inl x,inl y,inl z}).card = k K + 1 ∧
      ∀ u ∈ B, ∀ v ∈ B ∪ {inl x,inl y,inl z}, ¬ (old K).adj u v := by
  have tri : Leaves.IsTri Q {inl x,inl y,inl z} := ⟨_,_,_,xy,xz,yz,rfl⟩
  obtain ⟨B,sz,fr,no,_⟩ := full_witness K _ tri
  refine ⟨liftSet K B,subset K B,?_,?_⟩
  · have h := size_add K B {x,y,z}
    have size := Leaves.tri_size Q.oldPart (A := {x,y,z}) ⟨_,_,_,xy,xz,yz,rfl⟩
    rw [size,map_insert,map_insert,map_singleton] at h
    exact h.trans (by omega)
  · intro u hu v hv
    rcases mem_union.mp hv with m|m
    · exact free K fr u hu v m
    rcases u with t|w <;> simp only [liftSet,inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at hu
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact no (inl x) (by simp) w hu
    · exact no (inl y) (by simp) w hu
    · exact no (inl z) (by simp) w hu

end
end Price58.R6.Switches
