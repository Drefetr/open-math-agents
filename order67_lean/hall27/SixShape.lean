import order67_lean.hall27.SixMinimal
import order67_lean.hall27.SharedMask

/-! With four groups of four, every base vertex has a singleton in
some group. Removing that vertex and its neighbours leaves a saturated
independent triple alongside the remaining base positions. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

namespace SixShape
variable {F : Host} {I W : Set67} {B : V → Set67} {x : V}

theorem residual (h : Trial F I W B) (q : count I = 4)
    (size : ∀ i, I i → count (B i) = 4)
    (hit : ∀ i, I i → ∀ y, W y → 0 < into F (B i) y)
    (wx : W x) :
    ∃ M : Set67, count M = 3 ∧ Independent F M ∧ (∀ y, M y → ¬ W y) ∧
      SmallAlpha F (fun y => remSet F W x y ∨ M y) 3 := by
  have sing : ∃ i, I i ∧ into F (B i) x = 1 := by
    apply Classical.byContradiction
    intro no
    have lower : (count I : Int) ≤
        total (fun i => keep (I i) (max 0 ((into F (B i) x : Int) - 1))) := by
      rw [← indicator]
      apply total_le
      intro i
      by_cases ii : I i
      · have := hit i ii x wx
        have : into F (B i) x ≠ 1 := fun e => no ⟨i,ii,e⟩
        simp only [keep,if_pos ii]
        omega
      · simp [keep,ii]
    have := h.charge x (.inl wx)
    omega
  obtain ⟨i,ii,s⟩ := sing
  let M := fun v => B i v ∧ ¬ F.adj x v
  let D := remSet F W x
  have n : count M = 3 := by
    have lo : count M + into F (B i) x ≤ count (B i) :=
      count_disjoint_le (fun _ a => a.1) (fun _ a => a.1) (fun _ a b => a.2 b.2)
    have hi : count (B i) ≤ count M + into F (B i) x :=
      count_cover_le (fun v bv => (Classical.em (F.adj x v)).symm.imp
        (fun e => ⟨bv,e⟩) (fun e => ⟨bv,e⟩))
    have := size i ii
    omega
  refine ⟨M,n,fun u v a b => h.indep i ii u v a.1 b.1,
    fun v a => h.separate i ii v a.1,?_⟩
  intro U sub ind
  let C := fun v => U v ∧ M v
  let R := fun v => v = x ∨ (U v ∧ D v)
  have ext := h.single i ii C R (fun _ c => c.2.1)
    (fun _ a => a.elim (fun e => e.symm ▸ wx) (fun p => p.2.1))
    (by
      rintro u v (rfl|u') (rfl|v')
      · exact F.loopless _
      · exact v'.2.2.2
      · exact fun e => u'.2.2.2 (F.symm e)
      · exact ind u v u'.1 v'.1)
    (by
      rintro u v c (rfl|a) e
      · exact c.2.2 (F.symm e)
      · exact ind u v c.1 a.1 e)
  have cover := count_cover_le (S := C) (T := fun v => U v ∧ D v) (U := U)
    (fun v u => (sub v u).symm.imp (fun e => ⟨u,e⟩) (fun e => ⟨u,e⟩))
  have strict := count_lt (S := fun v => U v ∧ D v) (T := R)
    (v := x) (fun _ e => .inr e) (.inl rfl) (fun a => a.2.2.1 rfl)
  omega

theorem positive (h : Trial F I W B) (q : count I = 4) (z : count W = 6)
    (size : ∀ i, I i → count (B i) = 4)
    (hit : ∀ i, I i → ∀ y, W y → 0 < into F (B i) y)
    (wx : W x) : 1 ≤ into F W x := by
  obtain ⟨M,n,ind,sep,cap⟩ := residual h q size hit wx
  have massLo := mask_mass_full (M := M) (U := remSet F W x)
    h.tf (by rw [n]; exact cap) (fun y u m => sep y m u.1) ind
  have massHi : mass F M (remSet F W x) ≤ (count M : Int) * 2 := by
    rw [← total_keep]
    apply total_le
    intro y
    by_cases m : M y
    · have bound : into F (remSet F W x) y ≤ 2 :=
        rem_small (r := 2) wx h.alpha (L F (remSet F W x) y)
          (fun _ a => a.1) (fun i j a b e => h.tf y i j ⟨a.2,e,F.symm b.2⟩)
      simp only [keep,if_pos m]
      omega
    · simp [keep,m]
  rw [mass_symm] at massHi
  have := rem_count (F := F) wx
  omega

/-- A pair in the residual base sees at least two distinct members
of the saturated triple, or that pair could extend its non-neighbours. -/
private theorem two {M X D : Set67} (n : count M = 3)
    (m : Independent F M) (sep : ∀ y, M y → ¬ D y)
    (cap : SmallAlpha F (fun y => D y ∨ M y) 3)
    (sub : ∀ y, X y → D y) (nx : 2 ≤ count X) (ind : Independent F X) :
    2 ≤ count (fun y => M y ∧ ∃ v, X v ∧ F.adj y v) := by
  let K := fun y => M y ∧ ¬ ∃ v, X v ∧ F.adj y v
  have high := cap (fun y => K y ∨ X y)
    (fun y a => a.symm.imp (sub y) (fun b => b.1))
    (by
      rintro i j (a|a) (b|b) e
      · exact m i j a.1 b.1 e
      · exact a.2 ⟨j,b,e⟩
      · exact b.2 ⟨i,a,F.symm e⟩
      · exact ind i j a b e)
  have low := count_disjoint_le (S := K) (T := X) (U := fun y => K y ∨ X y)
    (fun _ a => .inl a) (fun _ a => .inr a) (fun y a b => sep y a.1 (sub y b))
  have cover := count_cover_le (S := K) (T := fun y => M y ∧ ∃ v, X v ∧ F.adj y v)
    (U := M) (fun y my => (Classical.em (∃ v, X v ∧ F.adj y v)).symm.imp
      (fun e => ⟨my,e⟩) (fun e => ⟨my,e⟩))
  have := Nat.le_trans low high
  omega

def NoSquare (F : Host) (D : Set67) : Prop :=
  ∀ P R : Set67, (∀ i, P i → D i) → (∀ j, R j → D j) →
    2 ≤ count P → 2 ≤ count R → Independent F P → Independent F R →
    (∀ i j, P i → R j → F.adj i j) → False

theorem no_square (h : Trial F I W B) (q : count I = 4)
    (size : ∀ i, I i → count (B i) = 4)
    (hit : ∀ i, I i → ∀ y, W y → 0 < into F (B i) y)
    (wx : W x) : NoSquare F (remSet F W x) := by
  obtain ⟨M,n,ind,sep,cap⟩ := residual h q size hit wx
  intro P R p r np nr ip ir edges
  have dis (y) (m : M y) (d : remSet F W x y) := sep y m d.1
  have u := two n ind dis cap p np ip
  have v := two n ind dis cap r nr ir
  have apart := count_disjoint_le (S := fun y => M y ∧ ∃ v, P v ∧ F.adj y v)
    (T := fun y => M y ∧ ∃ v, R v ∧ F.adj y v) (U := M)
    (fun _ e => e.1) (fun _ e => e.1) (by
      rintro y ⟨_,i,pi,yi⟩ ⟨_,j,rj,yj⟩
      exact h.tf y i j ⟨yi,edges i j pi rj,F.symm yj⟩)
  omega

end SixShape

/-- In the reduced six-position test, exclude isolated vertices and
squares among the non-neighbours of any base vertex. -/
def NoFourBases : Prop :=
  ∀ {F I W B}, Trial F I W B → Essential F I W B → count I = 4 → count W = 6 →
    6 ≤ twice (cut F W) → twice (cut F W) ≤ 10 →
    (∀ x, I x → count (B x) = 4) →
    (∀ x, I x → (∀ y, W y → 0 < into F (B x) y) ∧ 8 ≤ mass F W (B x)) →
    (∀ y, W y → 1 ≤ into F W y ∧ SixShape.NoSquare F (remSet F W y)) → False

theorem noFourMinimal_of_bases (test : NoFourBases) : NoFourMinimal := by
  intro F I W B tr ess q z lo hi size inc
  apply test tr ess q z lo hi size inc
  intro y wy
  have hit := fun i ii => (inc i ii).1
  exact ⟨SixShape.positive tr q z size hit wy, SixShape.no_square tr q size hit wy⟩

end Erdos151.Order67.LocalHall
