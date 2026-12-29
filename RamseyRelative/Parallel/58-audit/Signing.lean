import RootWalk
import LayerResponse
import ExtensionGraph
import HostCap
import Mathlib.Data.Fintype.Sum

/-! From actual marked links to the hypotheses of the adaptive walk.
A colour is defined on all old pairs but read only on ambient marks. -/
namespace Price58.Walk
open Finset Sum
variable {U : Type} {G : Graph (U ⊕ Fin 3)}

def roots (U : Type) : Finset (U ⊕ Fin 3) := (∅ : Finset U).disjSum univ

@[simp] theorem left_old (x : U) : inl x ∉ roots U := by simp [roots]
@[simp] theorem right_root (a : Fin 3) : inr a ∈ roots U := by simp [roots]
theorem three_roots (U : Type) : (roots U).card = 3 := by simp [roots]

def rim (G : Graph (U ⊕ Fin 3)) (a : Fin 3) (x y : U) :=
  G.adj (inr a) (inl x) ∧ G.adj (inr a) (inl y) ∧ G.oldPart.adj x y

theorem full_link (free : G.Free (roots U)) (a : Fin 3) (x : U) :
    Marked G (inr a) (inl x) ↔ ∃ y, rim G a x y := by
  constructor
  · rintro ⟨e,y|b,f,g⟩
    · exact ⟨y,e,G.symm f,G.symm g⟩
    · exact False.elim (free _ (right_root b) _ (right_root a) f)
  · rintro ⟨y,e,f,g⟩
    exact ⟨e,_,G.symm f,G.symm g⟩

structure Signing (G : Graph (U ⊕ Fin 3)) where
  c : U → U → Bool
  sym : ∀ x y, c x y = c y x
  good : ∀ x y z, G.oldPart.adj x y → G.oldPart.adj y z → G.oldPart.adj z x →
    ¬(c x y = c y z ∧ c y z = c z x)

namespace Signing
variable (s : Signing G)

def side (b : Bool) : Graph U where
  adj x y := G.oldPart.adj x y ∧ (Marked G (inl x) (inl y) → s.c x y = b)
  symm := fun {x y} e => ⟨G.oldPart.symm e.1, fun m => (s.sym y x).trans (e.2 m.symm)⟩
  loop := fun x e => G.oldPart.loop x e.1

theorem on_mark {x y : U} (m : Marked G (inl x) (inl y)) (b : Bool) :
    (s.side b).adj x y ↔ s.c x y = b :=
  ⟨fun e => e.2 m,fun e => ⟨m.1,fun _ => e⟩⟩

theorem both {x y : U} (l : (s.side true).adj x y) (r : (s.side false).adj x y) :
    Bare G (inl x) (inl y) :=
  ⟨l.1,fun w => Bool.noConfusion ((l.2 ⟨l.1,w⟩).symm.trans (r.2 ⟨l.1,w⟩))⟩

theorem triangleFree (b : Bool) : (s.side b).TriangleFree := by
  intro x y z xy xz yz
  have a := xy.2 ⟨xy.1,_,G.symm xz.1,G.symm yz.1⟩
  have d := yz.2 ⟨yz.1,_,xy.1,xz.1⟩
  have e := xz.2 ⟨xz.1,_,G.symm xy.1,yz.1⟩
  exact s.good x y z xy.1 yz.1 (G.symm xz.1)
    ⟨a.trans d.symm,d.trans (e.symm.trans (s.sym x z))⟩

theorem safe {t : Finset U} {b : Bool} (free : (s.side b).Free t) :
    Safe G (t.disjSum ∅) := by
  have opp (x : U) (hx : x ∈ t) (y : U) (hy : y ∈ t) (e : G.oldPart.adj x y) :
      s.c x y = !b := by
    have ne : s.c x y ≠ b := fun eq => free _ hx _ hy ⟨e,fun _ => eq⟩
    cases b <;> cases eq : s.c x y <;> simp_all
  constructor
  · rintro (x|i) hx (y|j) hy h <;> simp at hx hy
    exact free _ hx _ hy ⟨h.1,fun m => False.elim (h.2 m.2)⟩
  · rintro (x|i) hx (y|j) hy (z|k) hz a d e <;> simp at hx hy hz
    exact s.good x y z a d e ⟨(opp x hx y hy a).trans (opp y hy z hz d).symm,
      (opp y hy z hz d).trans (opp z hz x hx e).symm⟩

include s in
theorem old_good [DecidableEq U] (Q : Finset (U ⊕ Fin 3)) :
    Signable (frozen G (Q \ roots U)) := by
  let f : U ⊕ Fin 3 → U ⊕ Fin 3 → Bool
    | inl x, inl y => s.c x y
    | _, _ => false
  refine ⟨f,?_,?_⟩
  · rintro (x|i) (y|j) <;> first | rfl | exact s.sym _ _
  · rintro (x|i) (y|j) (z|k) a d e
    · exact s.good x y z a.1.1 d.1.1 e.1.1
    all_goals first
      | exact False.elim ((mem_sdiff.mp a.2.1).2 (right_root _))
      | exact False.elim ((mem_sdiff.mp d.2.1).2 (right_root _))
      | exact False.elim ((mem_sdiff.mp e.2.1).2 (right_root _))

end Signing

variable [DecidableEq U]

/-- A signing of any one-root core would restrict to a good signing
of the old labels, and its spokes would then solve the actual link. -/
theorem one_bad {Q : Finset (U ⊕ Fin 3)}
    (only : ∀ x y, Marked G x y → x ∈ Q)
    (force : ∀ s : Signing G, ∀ a, Inconsistent (s.side true) (rim G a)) (a : Fin 3) :
    ¬ Signable (frozen G (insert (inr a) (Q \ roots U))) := by
  rintro ⟨c,sw,split⟩
  let F := frozen G (insert (inr a) (Q \ roots U))
  have within (x y z : U) (xy : G.oldPart.adj x y)
      (yz : G.oldPart.adj y z) (zx : G.oldPart.adj z x) : F.adj (inl x) (inl y) := by
    have m : Marked G (inl x) (inl y) := ⟨xy,_,zx,G.symm yz⟩
    exact ⟨m,mem_insert_of_mem (mem_sdiff.mpr ⟨only _ _ m,left_old x⟩),
      mem_insert_of_mem (mem_sdiff.mpr ⟨only _ _ m.symm,left_old y⟩)⟩
  let s : Signing G :=
    ⟨fun x y => c (inl x) (inl y), fun _ _ => sw _ _, fun x y z xy yz zx =>
      split _ _ _ (within x y z xy yz zx) (within y z x yz zx xy) (within z x y zx xy yz)⟩
  apply force s a
  refine ⟨fun x => c (inr a) (inl x) = true,?_⟩
  rintro x y ⟨ax,ay,xy⟩
  have m : Marked G (inl x) (inl y) := ⟨xy,_,ax,ay⟩
  have f : F.adj (inl x) (inl y) :=
    ⟨m,mem_insert_of_mem (mem_sdiff.mpr ⟨only _ _ m,left_old x⟩),
      mem_insert_of_mem (mem_sdiff.mpr ⟨only _ _ m.symm,left_old y⟩)⟩
  have g : F.adj (inr a) (inl x) :=
    ⟨⟨ax,_,G.symm ay,G.symm xy⟩,mem_insert_self ..,f.2.1⟩
  have l : F.adj (inl y) (inr a) :=
    ⟨⟨G.symm ay,_,xy,G.symm ax⟩,f.2.2,mem_insert_self ..⟩
  have ne := split _ _ _ g f l
  rw [sw (inl y) (inr a)] at ne
  rw [s.on_mark m]
  change (c (inl x) (inl y) = true → _) ∧ (¬ c (inl x) (inl y) = true → _)
  dsimp only
  revert ne
  cases c (inr a) (inl x) <;> cases c (inl x) (inl y) <;>
    cases c (inr a) (inl y) <;> simp

end Price58.Walk
