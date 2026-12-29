import LayerKit74
import R6Contracts

/-!
Give the private extension the root convention of the shared contract.
The graph, all selectors, and the cap use exactly the same relabelling.
-/
namespace Price58.R6.LayerKit

open Finset Sum Walk
open scoped Classical

private def reorder {M Y : Type} : (M ⊕ Y) ⊕ Fin 3 ↪ (M ⊕ Fin 3) ⊕ Y where
  toFun
    | inl (inl x) => inl (inl x)
    | inl (inr u) => inr u
    | inr a => inl (inr a)
  inj' := by
    rintro ((x|u)|a) ((y|v)|b) h <;> simp_all

variable {h : ℕ} (C : Contracts.CoreKit h) {Y : Type} [Fintype Y] [DecidableEq Y]
    (L : LayerKit C.Q Y)

private def rooted : Graph ((C.M ⊕ Y) ⊕ Fin 3) where
  adj x y := L.enlarged.adj (reorder x) (reorder y)
  symm := L.enlarged.symm
  loop x := L.enlarged.loop (reorder x)

private theorem rel_bare (x y : (C.M ⊕ Y) ⊕ Fin 3)
    (b : Bare L.enlarged (reorder x) (reorder y)) : Bare (rooted C L) x y := by
  refine ⟨b.1,?_⟩
  rintro ⟨w,p,q⟩
  exact b.2 ⟨reorder w,p,q⟩

private theorem only_core (x : C.M ⊕ Y) (y : (C.M ⊕ Y) ⊕ Fin 3)
    (m : Marked (rooted C L) (inl x) y) : ∃ v : C.M, inl v = x := by
  cases x with
  | inl v => exact ⟨v,rfl⟩
  | inr u =>
    have b := rel_bare C L (inl (inr u)) y (L.bare u (reorder y) m.1)
    exact False.elim (b.2 m.2)

private theorem rooted_cap (s : Finset ((C.M ⊕ Y) ⊕ Fin 3))
    (hs : Safe (rooted C L) s) : s.card ≤ L.k := by
  rw [← card_map (s := s) reorder]
  apply L.safe_cap
  constructor
  · intro u hu v hv b
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    exact hs.1 x hx y hy (rel_bare C L x y b)
  · intro u hu v hv w hw a b c
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hw
    exact hs.2 x hx y hy z hz a b c

/-- Every contact is bare in this extension, so the bare degree into the
private layer counts exactly the preimages under the contact relation. -/
private theorem count_private (x : C.M ⊕ Fin 3) :
    bareCount (rooted C L)
        ((univ.map (.inr : Y ↪ C.M ⊕ Y)).disjSum ∅)
        (Sum.map (.inl : C.M ↪ C.M ⊕ Y) id x) =
      (univ.filter fun u => L.contact u x).card := by
  rw [bareCount, disjSum_empty, Finset.map_map, filter_map, card_map]
  apply congrArg card
  apply filter_congr
  intro u _
  change Bare (rooted C L) (Sum.map (.inl : C.M ↪ C.M ⊕ Y) id x) (inl (inr u)) ↔ _
  constructor
  · intro e
    cases x <;> exact e.1
  · intro e
    have b := L.bare u (inl x) e
    have rev : Bare L.enlarged (inl x) (inr u) :=
      ⟨L.enlarged.symm b.1,fun ⟨w,p,q⟩ => b.2 ⟨w,q,p⟩⟩
    apply rel_bare
    cases x <;> exact rev

/-- Use a single copy, with all old core labels and all private labels on
the old side of the three roots. This works at every signal multiplicity. -/
def toContract (C : Contracts.CoreKit h) {Y : Type} [Fintype Y] [DecidableEq Y]
    (L : LayerKit C.Q Y) : Contracts.LayerKit C where
  U := C.M ⊕ Y
  G := rooted C L
  e := .inl
  Y := univ.map .inr
  k := L.k
  induced := by rintro (x|a) (y|b) <;> exact Iff.rfl
  only := only_core C L
  selector := by
    refine L.selector (rooted C L).oldPart .inl .inr (by intro u x h; cases h)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (imageLink .inl C.link)
      (rim (rooted C L)) ?_ ?_
    · intro a x y r
      exact ⟨x,y,rfl,rfl,C.signals.covered a x y r⟩
    · intro a u v r
      have m : Marked (rooted C L) (inl u) (inl v) := ⟨r.2.2,_,r.1,r.2.1⟩
      obtain ⟨x,rfl⟩ := only_core C L _ _ m
      obtain ⟨y,rfl⟩ := only_core C L _ _ m.symm
      exact ⟨x,y,rfl,rfl,r⟩
  triangleLeaf := by
    rintro _ _ z ⟨x,y,rfl,rfl,l⟩ xz yz
    have xy := (C.signals.marked l).1
    have m : Marked (rooted C L) (inl z) (inl (inl x)) :=
      ⟨(rooted C L).symm xz,inl (inl y),yz,C.Q.symm xy⟩
    obtain ⟨w,rfl⟩ := only_core C L _ _ m
    exact L.triangleLeaf (rooted C L).oldPart .inl .inr (by intro u x h; cases h)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) x y w xy xz yz
  oneCap s hs _ := rooted_cap C L s hs
  cover := by
    intro u hu
    obtain ⟨y,_,rfl⟩ := mem_map.mp hu
    obtain ⟨B,hy,sz,free,_⟩ := L.cover y
    refine ⟨B.map .inr,map_subset_map.mpr (subset_univ _),mem_map_of_mem _ hy,
      (card_map _).trans sz,?_⟩
    intro v hv w hw
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
    exact free a ha b hb
  surplus a x := by
    have le := L.dominance a x
    rw [← count_private C L (inl x), ← count_private C L (inr a)] at le
    exact le

end Price58.R6.LayerKit
