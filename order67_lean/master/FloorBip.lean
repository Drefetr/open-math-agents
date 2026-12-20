import order67_lean.master.FloorTen

/-! A triangle-free graph of minimum degree three on six or seven
vertices has a vertex missing at most two other vertices. Its
neighbours see all three vertices on the other side. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical
variable {F : Host} {P A : Set67}

private theorem large_link (l : 6 ≤ count A) (u : count A ≤ 7)
    (lo : ∀ x, A x → 3 ≤ into F A x) :
    ∃ x, A x ∧ count A ≤ into F A x + 3 := by
  apply Classical.byContradiction
  intro no
  have eq : mass F A A = (count A : Int)*3 := by
    rw [←total_keep]
    apply total_congr
    intro i
    by_cases p : A i
    · have n : ¬ count A ≤ into F A i + 3 := fun t => no ⟨i,p,t⟩
      have := lo i p
      simp only [keep,if_pos p]
      omega
    simp [keep,p]
  rw [mass_edges] at eq
  obtain ⟨x,px⟩ := member (P := A) (by omega)
  exact no ⟨x,px,by have := lo x px; omega⟩

theorem small_side (tf : TF F) (l : 6 ≤ count A) (u : count A ≤ 7)
    (lo : ∀ x, A x → 3 ≤ into F A x) :
    ∃ S T : Set67, (∀ i, S i → A i) ∧ (∀ i, T i → A i) ∧
      (∀ i, A i → S i ∨ T i) ∧ (∀ i, S i → ¬ T i) ∧
      count S = 3 ∧ (∀ i j, S i → T j → F.adj i j) := by
  obtain ⟨x,px,big⟩ := large_link l u lo
  let T := link F A x
  let S := fun i => A i ∧ ¬ T i
  have sub (j : V) (tj : T j) (i : V) (q : link F A j i) : S i :=
    ⟨q.1,fun ti => tf x j i ⟨tj.2,q.2,F.symm ti.2⟩⟩
  have dis : count S + count T ≤ count A :=
    count_disjoint_le (fun _ a => a.1) (fun _ a => a.1) (fun _ a => a.2)
  change count A ≤ count T + 3 at big
  obtain ⟨y,ty⟩ := member (P := T) (by omega)
  have many : into F A y ≤ count S := count_mono (sub y ty)
  have size : count S = 3 := by have := lo y ty.1; omega
  refine ⟨S,T,fun _ a => a.1,fun _ a => a.1,?_,fun _ a => a.2,size,?_⟩
  · intro i a
    by_cases t : T i
    · exact Or.inr t
    exact Or.inl ⟨a,t⟩
  · intro i j si tj
    apply Classical.byContradiction
    intro miss
    have lt : into F A j < count S :=
      count_lt (sub j tj) si (fun q => miss (F.symm q.2))
    have := lo j tj.1
    omega

theorem small_side117 (h : Ten117 F P) (l : 6 ≤ count (classAt F P 5))
    (u : count (classAt F P 5) ≤ 7) :
    ∃ S T : Set67, (∀ i, S i → classAt F P 5 i) ∧
      (∀ i, T i → classAt F P 5 i) ∧ (∀ i, classAt F P 5 i → S i ∨ T i) ∧
      (∀ i, S i → ¬ T i) ∧ count S = 3 ∧ (∀ i j, S i → T j → F.adj i j) := by
  apply small_side h.triangleFree l u
  let A := classAt F P 5
  intro x p
  have lim : (count (link F P x) : Int)*6 ≤
      mass F (link F P x) P + (count (link F A x):Int) := by
    rw [←total_keep,←indicator]
    unfold mass
    rw [←total_add]
    apply total_le
    intro i
    by_cases q : link F P x i
    · have := five117 h i q.1
      simp only [keep,link,A,classAt,q.1,q.2,true_and,and_true]
      split <;> omega
    simp only [keep,if_neg q]
    split <;> omega
  have sm := h.localBound _ p.1
  rw [p.2] at sm
  change mass F (link F P x) P + 90 ≤ 117 at sm
  rw [show count (link F P x) = 5 from p.2] at lim
  change 3 ≤ count (link F A x)
  omega

end Erdos151.Order67.Master.Sparse
