import HostPrice

/-! Ambient safety and private triangle witnesses for a single embedded layer.
The confinement of marks is needed even for an induced copy, since bare pairs
are measured against all common neighbours of the larger graph. -/

namespace Price58.R6
open Finset Sum Walk

variable {T U : Type} [DecidableEq T] [DecidableEq U]
  {H : Graph (T ⊕ Fin 3)} {G : Graph (U ⊕ Fin 3)}
  {M Y : Finset T} {k : ℕ} (f : T ↪ U)
  (induced : ∀ x ∈ (M ∪ Y).disjSum (univ : Finset (Fin 3)),
    ∀ y ∈ (M ∪ Y).disjSum (univ : Finset (Fin 3)),
      G.adj (Sum.map f id x) (Sum.map f id y) ↔ H.adj x y)
  (only : ∀ x y, Marked G x y → x ∈ (M.map f).disjSum univ)

private theorem preimage75 {z : U ⊕ Fin 3}
    (hz : z ∈ (M.map f ∪ Y.map f).disjSum univ) :
    ∃ w ∈ (M ∪ Y).disjSum (univ : Finset (Fin 3)), Sum.map f id w = z := by
  cases z with
  | inl u =>
    rw [← map_union] at hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (inl_mem_disjSum.mp hz)
    exact ⟨inl x,inl_mem_disjSum.mpr hx,rfl⟩
  | inr a => exact ⟨inr a,inr_mem_disjSum.mpr (mem_univ _),rfl⟩

include induced only in
/-- No ambient triangle can turn a bare pair of the copy into a marked pair. -/
theorem liftCap75
    (cap : ∀ s, Safe H s → s ⊆ (M ∪ Y).disjSum univ → s.card ≤ k) :
    ∀ s, Safe G s → s ⊆ (M.map f ∪ Y.map f).disjSum univ → s.card ≤ k := by
  intro s hs sub
  let e : T ⊕ Fin 3 → U ⊕ Fin 3 := Sum.map f id
  let A := (M ∪ Y).disjSum (univ : Finset (Fin 3))
  let t := A.filter (fun u => e u ∈ s)
  have back : s ⊆ t.image e := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := preimage75 f (sub hz)
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hz⟩,rfl⟩
  have small : t ⊆ A := filter_subset _ _
  have hit (x) (hx : x ∈ t) : e x ∈ s := (mem_filter.mp hx).2
  have adj (x) (hx : x ∈ t) (y) (hy : y ∈ t) : H.adj x y → G.adj (e x) (e y) :=
    (induced x (small hx) y (small hy)).mpr
  refine (card_le_card back).trans (card_image_le.trans (cap t ⟨?_,?_⟩ small))
  · rintro x hx y hy ⟨xy,no⟩
    have p := adj x hx y hy xy
    refine hs.1 _ (hit x hx) _ (hit y hy) ⟨p,?_⟩
    rintro ⟨z,zx,zy⟩
    have hz := only z (e x) ⟨zx,e y,G.symm zy,G.symm p⟩
    obtain ⟨w,hw,rfl⟩ := preimage75 f (Y := Y)
      (disjSum_mono subset_union_left Subset.rfl hz)
    exact no ⟨w,(induced w hw x (small hx)).mp zx,(induced w hw y (small hy)).mp zy⟩
  · intro x hx y hy z hz xy yz zx
    exact hs.2 _ (hit x hx) _ (hit y hy) _ (hit z hz)
      (adj x hx y hy xy) (adj y hy z hz yz) (adj z hz x hx zx)

include induced only in
/-- A common neighbour of an embedded link is in the embedded core.
The corresponding private witness therefore transports with the same size. -/
theorem liftTriangle75 {link : T → T → Prop} {link' : U → U → Prop}
    (links : ∀ u v, link' u v → ∃ x ∈ M, ∃ y ∈ M,
      link x y ∧ H.oldPart.adj x y ∧ f x = u ∧ f y = v)
    (tri : ∀ x y z, link x y → H.oldPart.adj x z → H.oldPart.adj y z →
      ∃ B : Finset T, B ⊆ Y ∧ (B ∪ {x,y,z}).card = k+1 ∧
        ∀ u ∈ B, ∀ v ∈ B ∪ {x,y,z}, ¬ H.oldPart.adj u v) :
    ∀ x y z, link' x y → G.oldPart.adj x z → G.oldPart.adj y z →
      ∃ B : Finset U, B ⊆ Y.map f ∧ (B ∪ {x,y,z}).card = k+1 ∧
        ∀ u ∈ B, ∀ v ∈ B ∪ {x,y,z}, ¬ G.oldPart.adj u v := by
  have adj (x) (hx : x ∈ M ∪ Y) (y) (hy : y ∈ M ∪ Y) :
      G.oldPart.adj (f x) (f y) ↔ H.oldPart.adj x y :=
    induced _ (inl_mem_disjSum.mpr hx) _ (inl_mem_disjSum.mpr hy)
  intro u v w p uw vw
  obtain ⟨x,hx,y,hy,l,xy,rfl,rfl⟩ := links u v p
  have xM := mem_union_left Y hx
  have yM := mem_union_left Y hy
  have edge := (adj x xM y yM).mpr xy
  have hw := only (inl w) (inl (f x)) ⟨G.symm uw,inl (f y),vw,G.symm edge⟩
  obtain ⟨z,hz,rfl⟩ := mem_map.mp (inl_mem_disjSum.mp hw)
  have zM := mem_union_left Y hz
  obtain ⟨B,sub,size,free⟩ := tri x y z l ((adj x xM z zM).mp uw) ((adj y yM z zM).mp vw)
  have inside : B ∪ {x,y,z} ⊆ M ∪ Y :=
    union_subset (sub.trans subset_union_right)
      (insert_subset xM (insert_subset yM (singleton_subset_iff.mpr zM)))
  have eq : B.map f ∪ {f x,f y,f z} = (B ∪ {x,y,z}).map f := by
    rw [map_union,map_insert,map_insert,map_singleton]
  refine ⟨B.map f,map_subset_map.mpr sub,by rw [eq,card_map,size],?_⟩
  intro a ha b hb
  rw [eq] at hb
  obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
  obtain ⟨b',hb',rfl⟩ := mem_map.mp hb
  exact fun e => free a' ha' b' hb' ((adj a' (mem_union_right _ (sub ha')) b' (inside hb')).mp e)

end Price58.R6
