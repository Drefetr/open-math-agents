import order67_lean.master.FloorBip
import order67_lean.master.FloorRemove

/-! If there are six or seven fives, a side of three can be taken into an
independent set. Its exterior has cap seven and too few edges. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical
variable {F : Host} {P S T U : Set67}

private theorem cut_price {n k t : Nat} (l : 3 ≤ t) (u : t ≤ 4)
    (small : k + 3*t ≤ 15) (size : 36 ≤ n + t + k) (lim : n ≤ 29) :
    234 + (k:Int)*k/2 < 2*(val core7 n:Int) + 10*t + 12*k := by
  have ck : (List.range 30).all (fun i => (List.range 7).all (fun j =>
      (List.range 5).all (fun z => decide
        (3 ≤ z → j + 3*z ≤ 15 → 36 ≤ i + z + j →
          234 + (j:Int)*j/2 < 2*(val core7 i:Int) + 10*z + 12*j)))) = true := by decide +kernel
  have a := List.all_eq_true.mp ck n (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp b t (List.mem_range.mpr (by omega))) l small size

private theorem incident (F : Host) (P : Set67)
    (s : ∀ i, S i → classAt F P 5 i) (t : ∀ i, T i → classAt F P 5 i)
    (sz : count S = 3) (all : ∀ i j, S i → T j → F.adj i j)
    (up : ∀ i, U i → P i) (tu : ∀ i, T i → ¬ U i)
    (seen : ∀ i, U i → ∃ j, S j ∧ F.adj i j) :
    count U + 3*count T ≤ 15 := by
  have a : (count U:Int)*1 + (count T:Int)*3 ≤ mass F P S := by
    rw [← total_keep,← total_keep,← total_add]
    apply total_le
    intro i
    by_cases y : T i
    · have d : count S ≤ into F S i := count_mono fun j h => ⟨h,F.symm (all j i h y)⟩
      simp only [keep,if_neg (tu i y),if_pos y,if_pos (t i y).1]
      omega
    by_cases x : U i
    · obtain ⟨j,b,c⟩ := seen i x
      have d : 0 < into F S i := contains _ j ⟨b,c⟩
      simp only [keep,if_neg y,if_pos x,if_pos (up i x)]
      omega
    simp only [keep,if_neg x,if_neg y]
    split <;> omega
  have b : mass F S P = (count S:Int)*5 := by
    rw [← total_keep]
    apply total_congr
    intro i
    by_cases x : S i
    · simp [keep,x,(s i x).2]
    simp [keep,x]
  rw [mass_symm,b] at a
  omega

theorem improved117 (h : Ten117 F P) :
    count (classAt F P 5) = 0 ∨ 8 ≤ count (classAt F P 5) := by
  rcases least_fives117 h with z|lo
  · exact .inl z
  right
  apply Nat.le_of_not_gt
  intro hi
  obtain ⟨S,T,s,t,cover,st,sz,all⟩ := small_side117 h lo (by omega)
  have := count_cover_le cover
  have := count_disjoint_le s t st
  have low : 3 ≤ count T := by omega
  have top : count T ≤ 4 := by omega
  obtain ⟨v,sv⟩ := member (P := S) (by omega)
  obtain ⟨w,tw⟩ := member (P := T) (by omega)
  have is : Independent F S := fun i j a b e =>
    h.triangleFree i j w ⟨e,all j w b tw,F.symm (all i w a tw)⟩
  have it : Independent F T := fun i j a b e =>
    h.triangleFree v i j ⟨all v i sv a,e,F.symm (all v j sv b)⟩
  let U := fun i => P i ∧ ¬ T i ∧ ∃ j, S j ∧ F.adj i j
  have tu : ∀ i, T i → ¬ U i := fun _ e u => u.2.1 e
  have su : ∀ i, S i → ¬ U i := by
    intro i a u
    obtain ⟨j,b,c⟩ := u.2.2
    exact is i j a b c
  have high : ∀ i, U i → P i ∧ 6 ≤ into F P i := by
    intro i a
    have d := five117 h i a.1
    have ne : into F P i ≠ 5 := fun e =>
      (cover i ⟨a.1,e⟩).elim (fun x => su i x a) a.2.1
    exact ⟨a.1,by omega⟩
  have miss : ∀ i j, T i → U j → ¬ F.adj i j := by
    intro i j a b e
    obtain ⟨k,c,d⟩ := b.2.2
    exact h.triangleFree i j k ⟨e,d,all k i c a⟩
  have small := incident F P s t sz all (fun i a => (high i a).1) tu (fun i a => a.2.2)
  let R := fun i => P i ∧ ¬ S i ∧ ¬ T i ∧ ¬ U i
  have size : 36 ≤ count R + count T + count U := by
    have z : (count P:Int) ≤ (count R:Int) + count S + count T + count U := by
      simp only [← indicator,← total_add]
      apply total_le
      intro i
      by_cases a : P i <;> by_cases b : S i <;> by_cases c : T i <;> by_cases d : U i <;>
        simp [keep,R,a,b,c,d] <;> omega
    have := h.order
    omega
  have cap : Bound F R 7 := by
    intro I sub ind
    have al : Independent F (fun i => S i ∨ I i) := by
      have m : ∀ i j, S i → I j → ¬ F.adj i j := fun i j a b e =>
        (sub j b).2.2.2 ⟨(sub j b).1,(sub j b).2.2.1,i,a,F.symm e⟩
      rintro i j (a|a) (b|b)
      · exact is i j a b
      · exact m i j a b
      · exact fun e => m j i b a (F.symm e)
      exact ind i j a b
    have bound := h.bound _ (fun i a => a.elim (fun b => (s i b).1) (fun b => (sub i b).1)) al
    have le : count S + count I ≤ count (fun i => S i ∨ I i) :=
      count_disjoint_le (fun _ => Or.inl) (fun _ => Or.inr) (fun i a b => (sub i b).2.1 a)
    have := Nat.le_trans le bound
    omega
  have lim := limitCore7 F h.triangleFree R cap
  have floor := validCore7 (count R) F h.triangleFree R cap rfl
  have bound := remove_bound h (fun i a => (s i a).1) t high st su tu it miss
  have price := cut_price low top small size lim
  dsimp only [R] at floor bound price
  omega

def Ten39Search : Prop :=
  ∀ (F : Host) (P : Set67) (m : Nat), 117 ≤ m → m ≤ 118 →
    Candidate F P 10 39 m 110 overlapRow pairRow →
    (m = 117 → (∀ i, P i → 5 ≤ into F P i) ∧
      count (classAt F P 5) = count (classAt F P 7) ∧ count (classAt F P 5) ≤ 13 ∧
      (count (classAt F P 5) = 0 ∨ 8 ≤ count (classAt F P 5))) → False

theorem excluded_ten39 (h : Ten39Search) :
    ExcludeCandidates 10 39 117 118 110 overlapRow pairRow := by
  intro F P m l u c
  apply h F P m l u c
  rintro rfl
  exact ⟨five117 c,(shape117 c).1,(shape117 c).2,improved117 c⟩

end Erdos151.Order67.Master.Sparse
