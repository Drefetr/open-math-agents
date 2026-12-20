import order67_lean.master.PrivPairCheck
import order67_lean.master.PrivLayModel
import order67_lean.private41.Cheap

/-! Complete all disjoint-mask pairs simultaneously. The completion
has no triangle through a base point. Its independent subsets on at
most two selected groups satisfy the tested bound. -/
namespace Erdos151.Order67.Master.Priv.Pair
open Reduction Exterior41 Private41
open scoped Classical

def closure (F : Host) (A W : Set67) (D : V → Set67) : Host where
  adj x y := maskEdge F A W D x y ∧ x ≠ y
  symm := by
    rintro x y ⟨h,ne⟩
    refine ⟨?_,Ne.symm ne⟩
    rcases h with ⟨w,e⟩|⟨nx,ny,out,sep⟩
    · exact .inl ⟨w.symm,F.symm e⟩
    · exact .inr ⟨ny,nx,fun z a i j => out z a j i,fun z a i j => sep z a j i⟩
  loopless := fun _ h => h.2 rfl

structure Base (M : Host) (A W I : Set67) (D : V → Set67) : Prop where
  nine : count A = 9
  eleven : count W = 11
  sub : ∀ x, I x → A x
  four : count I = 4
  quads : ∀ x, I x → count (D x) = 4
  dis : ∀ x y, A x → D x y → ¬ W y
  unique : ∀ x x' y, A x → A x' → D x y → D x' y → x = x'
  ind : ∀ x, A x → Independent M (D x)
  tf : ∀ w, W w → ∀ i j, ¬Tri M w i j
  pairs : PairBounds M A W D
  room : ∀ w, W w → Private41.used M A D w ≤ 13 - (count A : Int) - (into M W w : Int)
  degree : ∀ x, W x → 2 ≤ into M W x ∧ into M W x ≤ 4
  band : 15 ≤ edges (cut M W) ∧ edges (cut M W) ≤ 18

variable {F M : Host} {A W I : Set67} {D : V → Set67} {x y : V}

theorem keepEdge (wx : W x) : (closure F A W D).adj x y ↔ F.adj x y := by
  constructor
  · rintro ⟨(h|h),_⟩
    · exact h.2
    · exact (h.1 wx).elim
  · intro e
    exact ⟨.inl ⟨.inl wx,e⟩,fun eq => F.loopless y (eq ▸ e)⟩

theorem counts (F : Host) (A W : Set67) (D : V → Set67) (S : Set67) (wx : W x) :
    into (closure F A W D) S x = into F S x :=
  congrArg count (funext fun _ => propext (and_congr_right fun _ => keepEdge wx))

theorem assemble (f : PairTested F A W D) (a : count A = 9) (z : count W = 11)
    (lo : 15 ≤ edges (cut F W)) (hi : edges (cut F W) ≤ 18)
    (sub : ∀ i, I i → A i) (n : count I = 4) (size : ∀ i, I i → count (D i) = 4) :
    Base (closure F A W D) A W I D := by
  let M := closure F A W D
  have base (S : Set67) (s : ∀ x, S x → W x) (ind : Independent F S) : count S ≤ 4 := by
    have p := f.pair (fun _ => False) (fun _ h => h.elim)
      (by rw [count_empty (fun _ h => h)];decide) S (fun _ h => .inl (s _ h)) (by
        rintro i j si sj (h|h)
        · exact ind _ _ si sj h.2
        · exact h.1 (s _ si))
    rw [count_empty (fun _ h => h)] at p
    omega
  refine ⟨a,z,sub,n,size,f.dis,f.unique,?_,?_,?_,?_,?_,?_⟩
  · intro i ai x y xi yi e
    rcases e.1 with ⟨w,_⟩|⟨_,_,u,_⟩
    · exact w.elim (f.dis _ _ ai xi) (f.dis _ _ ai yi)
    · exact u i ai xi yi
  · intro w ww i j h
    have wi := (keepEdge ww).mp h.1
    have wj := (keepEdge ww).mp (M.symm h.2.2)
    rcases h.2.1.1 with e|u
    · exact f.tf w i j ⟨wi,e.2,F.symm wj⟩
    · exact u.2.2.2 w ww wi wj
  · intro J inc small S incl ind
    apply f.pair J inc small S incl
    intro i j si sj e
    by_cases ne : i ≠ j
    · exact ind _ _ si sj ⟨e,ne⟩
    have eq : i = j := Classical.byContradiction (fun h => ne h)
    subst j
    rcases e with h|h
    · exact F.loopless i h.2
    · rcases incl _ si with w|⟨x,jx,xi⟩
      · exact h.1 w
      · exact h.2.2.1 x (inc _ jx) xi xi
  · intro w ww
    unfold Private41.used
    simp only [counts F A W D _ ww]
    exact f.room w ww
  · intro x wx
    rw [counts F A W D W wx]
    have := degree4 f.tf base wx
    omega
  · have eq : cut M W = cut F W :=
      Graph.ext (fun _ _ h => ⟨(keepEdge h.2.1).mp h.1,h.2⟩)
        (fun _ _ h => ⟨(keepEdge h.2.1).mpr h.1,h.2⟩)
    change 15 ≤ edges (cut M W) ∧ edges (cut M W) ≤ 18
    rw [eq]
    exact ⟨lo,hi⟩

theorem Base.degreeSum (h : Base M A W I D) :
    let a := count (fun x => W x ∧ into M W x = 2)
    let b := count (fun x => W x ∧ into M W x = 4)
    allowed a b := by
  let S := fun x => W x ∧ into M W x = 2
  let T := fun x => W x ∧ into M W x = 4
  have eq : (count W : Int) * 3 + (count T : Int) = 2 * edges (cut M W) + (count S : Int) := by
    rw [← countIntoSum,← total_keep,← indicator,← indicator]
    unfold over
    rw [← total_add,← total_add]
    apply total_congr
    intro x
    by_cases wx : W x
    · have := h.degree x wx
      simp only [Exterior41.keep,S,T,wx,if_true,true_and]
      split <;> split <;> omega
    · simp [Exterior41.keep,S,T,wx]
  rw [h.eleven] at eq
  have := h.band
  change allowed (count S) (count T)
  unfold allowed
  omega

end Erdos151.Order67.Master.Priv.Pair
