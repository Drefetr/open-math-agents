import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-! Independent sets of up to four labels in a triangle-free relation.
The last step uses the parity of the number of ordered incidences. -/
namespace Erdos151.Order67.Master
open scoped Classical

def omitGain (L : Int) : Int :=
  (if 1 ≤ L then 1 else 0) + (if 3 ≤ L then 1 else 0) +
  (if 6 ≤ L then 1 else 0) + (if 9 ≤ L then 1 else 0)

variable {α : Type} {R : α → α → Prop}

private def Pick (R : α → α → Prop) (S : Finset α) (k : Nat) : Prop :=
  ∃ T : Finset α, T ⊆ S ∧ k ≤ T.card ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ R x y

private theorem incidence_even (sym : ∀ {i j}, R i j → R j i) (loop : ∀ i, ¬ R i i)
    (S : Finset α) : ∃ k : Nat, (∑ x ∈ S, (S.filter (R x)).card) = 2*k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S out ih =>
    obtain ⟨k,h⟩ := ih
    have delta (y : α) :
        ((insert x S).filter (R y)).card = (S.filter (R y)).card + if R x y then 1 else 0 := by
      rw [Finset.filter_insert]
      have nmem : x ∉ S.filter (R y) := fun mem => out (Finset.mem_filter.mp mem).1
      by_cases e : R x y
      · rw [if_pos e,if_pos (sym e),Finset.card_insert_of_notMem nmem]
      rw [if_neg e,if_neg (fun t => e (sym t)),Nat.add_zero]
    refine ⟨k + (S.filter (R x)).card,?_⟩
    rw [Finset.sum_insert out,delta,if_neg (loop x)]
    have aux := Finset.sum_congr (s₁ := S) (s₂ := S) rfl (fun y _ => delta y)
    rw [aux,Finset.sum_add_distrib,h,← Finset.card_filter (R x) S]
    change (S.filter (R x)).card + 0 + (2*k + (S.filter (R x)).card) = _
    omega

private theorem lift_pick {S : Finset α} {k b : Nat}
    (sym : ∀ {i j}, R i j → R j i) (loop : ∀ i, ¬ R i i)
    (tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R x z → ¬ R y z)
    (prev : ∀ T ⊆ S, b ≤ T.card → Pick R T k) (bad : ¬ Pick R S (k+1)) :
    ∀ x ∈ S, (S.filter (R x)).card ≤ k ∧ S.card ≤ (S.filter (R x)).card + b := by
  intro x hx
  constructor
  · apply Nat.le_of_not_gt
    intro many
    apply bad
    refine ⟨S.filter (R x),Finset.filter_subset _ _,many,?_⟩
    intro y hy z hz
    obtain ⟨a,c⟩ := Finset.mem_filter.mp hy
    obtain ⟨d,e⟩ := Finset.mem_filter.mp hz
    exact tri x hx y a z d c e
  apply Nat.le_of_not_gt
  intro few
  let F := (S.erase x).filter (fun y => ¬ R x y)
  have count := Finset.card_filter_add_card_filter_not (s := S.erase x) (R x)
  rw [Finset.filter_erase,Finset.erase_eq_of_notMem
    (show x ∉ S.filter (R x) from fun h => loop x (Finset.mem_filter.mp h).2),
    Finset.card_erase_of_mem hx] at count
  have enough : b ≤ F.card := by unfold F; omega
  have subset : F ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  obtain ⟨T,inc,big,ind⟩ := prev F subset enough
  have out : x ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (inc h)).1).1 rfl
  have miss (y) (hy : y ∈ T) : ¬ R x y := (Finset.mem_filter.mp (inc hy)).2
  apply bad
  refine ⟨insert x T,Finset.insert_subset hx (inc.trans subset),?_,?_⟩
  · rw [Finset.card_insert_of_notMem out]
    omega
  intro y hy z hz
  rcases Finset.mem_insert.mp hy with rfl|hy₁ <;> rcases Finset.mem_insert.mp hz with rfl|hz₁
  · exact loop _
  · exact miss _ hz₁
  · exact fun h => miss _ hy₁ (sym h)
  · exact ind _ hy₁ _ hz₁

private theorem choose_independent (sym : ∀ {i j}, R i j → R j i) (loop : ∀ i, ¬ R i i)
    {S : Finset α} (tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R x z → ¬ R y z) :
    (1 ≤ S.card → Pick R S 1) ∧ (3 ≤ S.card → Pick R S 2) ∧
    (6 ≤ S.card → Pick R S 3) ∧ (9 ≤ S.card → Pick R S 4) := by
  have prev_one (T : Finset α) (_ : T ⊆ S) (lo : 1 ≤ T.card) : Pick R T 1 := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp lo
    exact ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp,by simp [loop]⟩
  have prev_two (T : Finset α) (sub : T ⊆ S) (lo : 3 ≤ T.card) : Pick R T 2 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    have := lift_pick (R:=R) sym loop (S:=T) (k:=1) (b:=1)
      (fun i hi j hj l hl => tri i (sub hi) j (sub hj) l (sub hl))
      (fun U hu => prev_one U (hu.trans sub)) bad x hx
    omega
  have prev_three (T : Finset α) (sub : T ⊆ S) (lo : 6 ≤ T.card) : Pick R T 3 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    have := lift_pick (R:=R) sym loop (S:=T) (k:=2) (b:=3)
      (fun i hi j hj l hl => tri i (sub hi) j (sub hj) l (sub hl))
      (fun U hu => prev_two U (hu.trans sub)) bad x hx
    omega
  refine ⟨prev_one S (by exact fun _ h => h),prev_two S (by exact fun _ h => h),
    prev_three S (by exact fun _ h => h),?_⟩
  intro lo
  apply Classical.byContradiction
  intro bad
  have bounds := lift_pick (R:=R) sym loop (k:=3) (b:=6) tri prev_three bad
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have size : S.card = 9 := by have := bounds x hx; omega
  have exact_degree (y) (hy : y ∈ S) : (S.filter (R y)).card = 3 := by
    have := bounds y hy
    omega
  obtain ⟨k,h⟩ := incidence_even (R:=R) sym loop S
  rw [Finset.sum_congr rfl exact_degree,Finset.sum_const,size] at h
  change 27 = 2*k at h
  omega

theorem omission_independent (sym : ∀ {i j}, R i j → R j i) (loop : ∀ i, ¬ R i i)
    {S : Finset α} (tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R x z → ¬ R y z)
    {L : Int} (lo : L ≤ S.card) :
    ∃ T : Finset α, T ⊆ S ∧ omitGain L ≤ T.card ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ R x y := by
  obtain ⟨one,two,three,four⟩ := choose_independent (R:=R) sym loop tri
  have pick : Pick R S (omitGain L).toNat := by
    unfold omitGain
    split_ifs <;> first | omega | skip
    · exact four (by omega)
    · exact three (by omega)
    · exact two (by omega)
    · exact one (by omega)
    · exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  obtain ⟨T,sub,h,ind⟩ := pick
  exact ⟨T,sub,by omega,ind⟩

end Erdos151.Order67.Master
