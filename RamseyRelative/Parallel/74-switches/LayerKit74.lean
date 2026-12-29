import Leaves73

/-! Interface for one private layer on a fixed core. The incidences used
by the selector and the incidences used by the safe cap are the same. -/
namespace Price58.R6
open Finset Sum Classical

variable {M : Type} [Fintype M] [DecidableEq M]

structure LayerKit (Q : Graph (M ⊕ Fin 3)) (Y : Type) [Fintype Y] [DecidableEq Y] where
  H : Graph Y
  contact : Y → M ⊕ Fin 3 → Prop
  k : ℕ
  point : Y
  tf : H.TriangleFree
  unique : ∀ u x y, contact u x → contact u y → x = y
  fibres : ∀ u v x, contact u x → contact v x → ¬ H.adj u v
  dominance : ∀ (a : Fin 3) (x : M),
    (univ.filter fun u => contact u (inl x)).card + 4 * (Fintype.card (M ⊕ Fin 3) - 1) <
      (univ.filter fun u => contact u (inr a)).card
  cap : ∀ S B, Leaves.Misses Q S → H.Free B →
    (∀ x ∈ S, ∀ y ∈ B, ¬ contact y x) → S.card + B.card ≤ k
  cover : ∀ y : Y, ∃ B : Finset Y, y ∈ B ∧ B.card = k ∧ H.Free B ∧
    ∀ x, ∃ z ∈ B, contact z x
  selector : ∀ {U : Type} [DecidableEq U] (G : Graph U) (f : M ↪ U) (g : Y ↪ U),
    (∀ u x, g u ≠ f x) →
    (∀ u v, H.adj u v ↔ G.adj (g u) (g v)) →
    (∀ u x, contact u (inl x) ↔ G.adj (g u) (f x)) →
    ∀ (link : U → U → Prop) (rim : Fin 3 → U → U → Prop),
    (∀ a x y, Walk.rim Q a x y → link (f x) (f y)) →
    (∀ a u v, rim a u v → ∃ x y, f x = u ∧ f y = v ∧ Walk.rim Q a x y) →
    SelectorData G (univ.map f) (univ.map g) link k rim
  triangleLeaf : ∀ {U : Type} [DecidableEq U] (G : Graph U) (f : M ↪ U) (g : Y ↪ U),
    (∀ u x, g u ≠ f x) →
    (∀ u v, H.adj u v ↔ G.adj (g u) (g v)) →
    (∀ u x, contact u (inl x) ↔ G.adj (g u) (f x)) →
    ∀ x y z, Q.oldPart.adj x y → Q.oldPart.adj x z → Q.oldPart.adj y z →
    ∃ B ⊆ univ.map g, (B ∪ {f x,f y,f z}).card = k + 1 ∧
      ∀ u ∈ B, ∀ v ∈ B ∪ {f x,f y,f z}, ¬ G.adj u v

namespace LayerKit
variable {Y : Type} [Fintype Y] [DecidableEq Y] {Q : Graph (M ⊕ Fin 3)} (L : LayerKit Q Y)

/-- The extension with the whole core on the left, including roots. -/
def enlarged : Graph ((M ⊕ Fin 3) ⊕ Y) where
  adj
    | inl x, inl y => Q.adj x y
    | inr u, inr v => L.H.adj u v
    | inl x, inr u | inr u, inl x => L.contact u x
  symm := by
    rintro (x|u) (y|v) e
    · exact Q.symm e
    · exact e
    · exact e
    · exact L.H.symm e
  loop := by
    rintro (x|u)
    · exact Q.loop x
    · exact L.H.loop u

theorem induced (x y : M ⊕ Fin 3) : L.enlarged.adj (inl x) (inl y) ↔ Q.adj x y := Iff.rfl

theorem bare (u : Y) (v : (M ⊕ Fin 3) ⊕ Y) (e : L.enlarged.adj (inr u) v) :
    Walk.Bare L.enlarged (inr u) v := by
  refine ⟨e,?_⟩
  rintro ⟨w,h,g⟩
  rcases w with x|w <;> rcases v with y|v
  · change Q.adj x y at g
    exact Q.loop x ((L.unique u y x e h) ▸ g)
  · exact L.fibres u v x h g e
  · exact L.fibres w u y g e h
  · exact L.tf h g e

/-- Forward core edges suffice for triangles. Edges touching the private
part must remain bare in the ambient graph, including outside centres. -/
theorem embedded_cap {U : Type} (G : Graph U) (f : (M ⊕ Fin 3) ↪ U) (g : Y ↪ U)
    (core : ∀ x y, Q.adj x y → G.adj (f x) (f y))
    (inside : ∀ u v, L.H.adj u v → Walk.Bare G (g u) (g v))
    (cross : ∀ u x, L.contact u x → Walk.Bare G (g u) (f x))
    {s : Finset U} (hs : Walk.Safe G s) (S : Finset (M ⊕ Fin 3)) (B : Finset Y)
    (ss : S.map f ⊆ s) (sb : B.map g ⊆ s) : S.card + B.card ≤ L.k := by
  have sc x (hx : x ∈ S) := ss (mem_map_of_mem f hx)
  have sp u (hu : u ∈ B) := sb (mem_map_of_mem g hu)
  refine L.cap S B ?_ (fun u hu v hv e => hs.1 _ (sp u hu) _ (sp v hv) (inside u v e))
    (fun x hx u hu e => hs.1 _ (sp u hu) _ (sc x hx) (cross u x e))
  rintro _ ⟨x,y,z,xy,xz,yz,rfl⟩ sub
  exact hs.2 _ (sc x (sub (by simp))) _ (sc y (sub (by simp))) _ (sc z (sub (by simp)))
    (core _ _ xy) (core _ _ yz) (G.symm (core _ _ xz))

theorem safe_cap (s : Finset ((M ⊕ Fin 3) ⊕ Y)) (hs : Walk.Safe L.enlarged s) :
    s.card ≤ L.k := by
  rw [← card_toLeft_add_card_toRight]
  exact L.embedded_cap L.enlarged .inl .inr (fun _ _ e => e)
    (fun u v => L.bare u (inr v)) (fun u x => L.bare u (inl x)) hs _ _
    (map_inl_subset_iff_subset_toLeft.mpr Subset.rfl)
    (map_inr_subset_iff_subset_toRight.mpr Subset.rfl)

/-- Equality is attained with any prescribed private point and without
taking any core label. -/
theorem tight (y : Y) : ∃ B : Finset ((M ⊕ Fin 3) ⊕ Y), inr y ∈ B ∧
    B ⊆ (∅ : Finset (M ⊕ Fin 3)).disjSum univ ∧ B.card = L.k ∧
    L.enlarged.Free B ∧ Walk.Safe L.enlarged B := by
  obtain ⟨A,hy,n,f,_⟩ := L.cover y
  have independent : L.enlarged.Free (A.map .inr) := by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
    exact f _ hx _ hz
  refine ⟨A.map .inr,mem_map_of_mem _ hy,?_,(card_map _).trans n,independent,?_,?_⟩
  · rw [empty_disjSum]
    exact map_subset_map.mpr (subset_univ _)
  · exact fun _ hx _ hz e => independent _ hx _ hz e.1
  · exact fun _ hx _ hz _ _ e => False.elim (independent _ hx _ hz e)

end LayerKit
end Price58.R6
