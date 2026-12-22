import order67_lean.master.ContactFloor
import order67_lean.master.BusyConflict35

/-! Exchange one or two anchors for two disjoint independent families.
The absence of a conflict forbids both a bare edge and a triangle
through any retained anchor. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.bare_rev Pure.indep_bare from order67_lean.lowerprices.Pure
variable {G : Host} {x y : V} {A U Z : Set67}

private theorem join_set (safe : Reduction.Safe G A) (ind : Independent G U)
    (fit : ∀ i, U i → fits G A i) : Reduction.Safe G (fun i => A i ∨ U i) := by
  constructor
  · rintro i (a|u) j (b|v) k (c|w) t
    · exact safe.1 i a j b k c t
    · exact (fit k w).2 i a j b t.rotate.rotate
    · exact (fit j v).2 k c i a t.rotate
    · exact ind j k v w t.2.1
    · exact (fit i u).2 j b k c t
    · exact ind k i w u t.2.2
    · exact ind i j u v t.1
    exact ind i j u v t.1
  rintro i (a|u) j (b|v) e
  · exact safe.2 i a j b e
  · exact (fit j v).1 i a (Pure.bare_rev e)
  · exact (fit i u).1 j b e
  exact ind i j u v e.1

theorem exchange (cap : Cap G) (anchors : ∀ i, A i → Reduction.Bare G x i)
    (ui : Independent G U) (zi : Independent G Z)
    (uo : ∀ u, U u → ¬ G.adj x u) (zo : ∀ z, Z z → ¬ G.adj x z)
    (apart : ∀ z, Z z → ¬ U z)
    (ua : ∀ u, U u → ∀ i, A i → ¬ Reduction.Bare G u i)
    (za : ∀ z, Z z → ∀ i, A i → ¬ Reduction.Bare G z i)
    (free : ∀ z, Z z → ∀ u, U u → ¬ Busy35.blocks G x z u) :
    count A + count U + count Z ≤ 13 := by
  have ai : Independent G A := fun i j a b => Pure.indep_bare G x _ _ (anchors i a) (anchors j b)
  have sa : Reduction.Safe G A :=
    ⟨fun i a j b _ _ t => ai i j a b t.1,fun i a j b e => ai i j a b e.1⟩
  have su := join_set sa ui (fun i u => ⟨ua i u,fun j b k c t => ai j k b c t.2.1⟩)
  have all : Reduction.Safe G (fun i => (A i ∨ U i) ∨ Z i) := by
    apply join_set su zi
    intro z hz
    constructor
    · rintro i (a|u) e
      · exact za z hz i a e
      exact free z hz i u ⟨e.1,.inl e⟩
    rintro i (a|u) j (b|v) t
    · exact ai i j a b t.2.1
    · exact free z hz j v ⟨G.symm t.2.2,.inr ⟨i,⟨anchors i a,t.1⟩,G.symm t.2.1⟩⟩
    · exact free z hz i u ⟨t.1,.inr ⟨j,⟨anchors j b,G.symm t.2.2⟩,t.2.1⟩⟩
    exact ui i j u v t.2.1
  have a : count A + count U ≤ count (fun i => A i ∨ U i) :=
    count_disjoint_le (fun _ h => Or.inl h) (fun _ h => Or.inr h)
      (fun i a u => uo i u (anchors i a).1)
  have b : count (fun i => A i ∨ U i) + count Z ≤ 13 := by
    apply Nat.le_trans _ (cap _ all)
    exact count_disjoint_le (fun _ h => Or.inl h) (fun _ h => Or.inr h)
      (fun i au z => au.elim (fun a => zo i z (anchors i a).1) (apart i z))
  omega

theorem single_only {u i : V} (s : Pure.single G x y u)
    (a : G.adj x i) (e : Reduction.Bare G u i) : i = y := by
  exact Exterior41.one (A := fun w => G.adj x w ∧ Reduction.Bare G u w)
    (Nat.le_of_eq s.2.1) ⟨a,e⟩ ⟨s.2.2.1,s.2.2.2⟩

theorem single_ind (sub : ∀ u, U u → Pure.single G x y u) : Independent G U :=
  fun i j a b => Pure.indep_bare G y i j (Pure.bare_rev (sub i a).2.2.2)
    (Pure.bare_rev (sub j b).2.2.2)

theorem one_exchange (cap : Cap G) (d : Reduction.bareDegree G x = 11)
    (xy : Reduction.Bare G x y) (sub : ∀ u, U u → Pure.single G x y u)
    (zero : ∀ z, Z z → Pure.zeros G x z) (zi : Independent G Z)
    (free : ∀ z, Z z → ∀ u, U u → ¬ Busy35.blocks G x z u) :
    count U + count Z ≤ 3 := by
  let A := fun i => Reduction.Bare G x i ∧ i ≠ y
  have large : Reduction.bareDegree G x ≤ count A + count (fun i => i = y) := by
    refine count_cover_le fun i a => ?_
    by_cases e : i = y
    · exact .inr e
    exact .inl ⟨a,e⟩
  rw [count_singleton] at large
  have small := exchange cap (A := A) (x := x) (fun _ a => a.1) (single_ind sub) zi
    (fun i u => (sub i u).1.1.2) (fun i z => (zero i z).2.1)
    (fun i z u => (zero i z).2.2 ⟨y,xy,Pure.bare_rev (sub i u).2.2.2⟩)
    (fun i u j a e => a.2 (single_only (sub i u) a.1.1 e))
    (fun i z j a e => (zero i z).2.2 ⟨j,a.1,Pure.bare_rev e⟩) free
  omega

end Erdos151.Order67.Master.Conflict37
