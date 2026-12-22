import order67_lean.master.CrossFlip
import order67_lean.selection32.OddConflict

/-! The bad column is kept unassigned. It contains at least five labels,
so the proper cut on the other at most two labels can respect every
exterior chord reaching that column. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Selection32 Selection32.Conflict
open scoped Classical

private theorem bool_alt {x y : Bool} (e : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

private theorem bool_pick {x y : Bool} (t : Bool) (e : x ≠ y) :
    x = t ∨ y = t := by
  cases x <;> cases y <;> cases t <;> simp_all

theorem cross_colour {G : Host} (k : K4Free G) (d : Labels (Cross G))
    (seven : count d.L ≤ 7) (b : Paint) (sym : ∀ i j, b i j = b j i) :
    ∃ p : V → Option Bool,
      (∀ i j, d.L i → d.L j → d.right i = d.right j →
        G.adj (d.left i) (d.left j) → p i = (p j).map Bool.not) ∧
      (∀ i j, d.L i → d.L j → d.left i = d.left j → G.adj (d.right i) (d.right j) →
        p i = some (!(b (d.right i) (d.right j))) ∨
        p j = some (!(b (d.right i) (d.right j)))) := by
  by_cases bip : Link.Bip (inner d) d.L
  · obtain ⟨p,h⟩ := flip_pair k seven bip b sym
    refine ⟨fun i => some (p i),?_,?_⟩
    · intro i j hi hj eq ij
      have sep : p i ≠ p j := fun e =>
        G.loopless _ ((h i j hi hj (.inr ⟨eq,ij⟩) e).1 ▸ ij)
      exact congrArg some (bool_alt sep)
    intro i j hi hj eq ij
    by_cases e : p i = p j
    · exact .inl (congrArg some (bool_alt (h i j hi hj (.inl ⟨eq,ij⟩) e).2))
    exact (bool_pick _ e).imp (congrArg some) (congrArg some)
  let col := fun v i => d.L i ∧ d.right i = v
  have bad : ∃ v, ¬ Link.Bip (graph d) (col v) := by
    apply Classical.byContradiction
    intro no
    have good (v : V) : Link.Bip (graph d) (col v) :=
      Classical.byContradiction fun n => no ⟨v,n⟩
    apply bip
    let p := fun v => Classical.choose (good v)
    refine ⟨fun i => p (d.right i) i,?_⟩
    intro i j hi hj ij
    change p (d.right i) i ≠ p (d.right j) j
    rw [← ij.1]
    exact Classical.choose_spec (good (d.right i)) i j ⟨hi,rfl⟩ ⟨hj,ij.1.symm⟩ (.inr ij)
  obtain ⟨v,odd⟩ := bad
  let rest : Set67 := fun i => d.L i ∧ d.right i ≠ v
  have tf : WitnessCore.TriangleFreeOn (graph d) (col v) :=
    fun i j l hi hj hl => triangleFree k d i j l hi.1 hj.1 hl.1
  have size : 5 ≤ count (col v) := by
    apply Nat.le_of_not_gt
    intro no
    have := Odd.five tf (by omega) odd
    omega
  have sep : count (col v) + count rest ≤ count d.L :=
    count_disjoint_le (fun _ e => e.1) (fun _ e => e.1) (fun _ r s => s.2 r.2)
  let F := fun i => G.adj (d.right i) v ∧ G.adj v (d.left i)
  have indep : ∀ i j, rest i → rest j → F i → F j → ¬ (graph d).adj i j := by
    intro i j hi hj fi fj
    have a := (d.valid i hi.1).2.2.1
    have c := (d.valid j hj.1).2.2.1
    rintro (⟨e,h⟩|⟨e,h⟩)
    · exact k _ _ _ _ (G.symm fi.2) a (e.symm ▸ c) ⟨G.symm fi.1,h,fj.1⟩
    exact k _ _ _ _ fi.1 (G.symm a) (G.symm (e.symm ▸ c)) ⟨fi.2,h,G.symm fj.2⟩
  obtain ⟨p,force,cut⟩ := Odd.pairCut (H := graph d) (L := rest) (by omega) F
    (fun i => !(b (d.right i) v)) indep
  refine ⟨fun i => if d.right i = v then none else some (p i),?_,?_⟩
  · intro i j hi hj eq ij
    by_cases a : d.right i = v
    · simp [a,← eq]
    have c : d.right j ≠ v := fun h => a (eq.trans h)
    simp only [if_neg a,if_neg c]
    exact congrArg some (bool_alt (cut i j ⟨hi,a⟩ ⟨hj,c⟩ (.inr ⟨eq,ij⟩)))
  intro i j hi hj eq ij
  by_cases a : d.right i = v
  · have c : d.right j ≠ v := fun h => G.loopless _ (a.trans h.symm ▸ ij)
    have f : F j := ⟨a ▸ G.symm ij,by rw [← a,← eq];exact G.symm (d.valid i hi).2.2.1⟩
    exact .inr (by simp only [if_neg c,force j ⟨hj,c⟩ f,a,sym v (d.right j)])
  by_cases c : d.right j = v
  · have f : F i := ⟨c ▸ ij,by rw [← c,eq];exact G.symm (d.valid j hj).2.2.1⟩
    exact .inl (by simp only [if_neg a,force i ⟨hi,a⟩ f,c])
  simp only [if_neg a,if_neg c]
  exact (bool_pick _ (cut i j ⟨hi,a⟩ ⟨hj,c⟩ (.inl ⟨eq,ij⟩))).imp
    (congrArg some) (congrArg some)

end Erdos151.Order67.Master
