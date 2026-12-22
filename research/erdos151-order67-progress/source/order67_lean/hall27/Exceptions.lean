import order67_lean.hall27.LocalHall

/-! Unconditional failure analysis on the actual exterior. Each alternative
uses the chosen marked singles and the bare fibres of the same anchor set. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {G F : Host} {S A W : Set67} {B : V → Set67} {c : Paint}

theorem caps_or_exception (h : GroupData F A W B) (hi : count A ≤ 13) :
    PrivateCaps (count A) (count W) (budget A B) ∨
    (count A = 8 ∧ count W = 17 ∧ 22 ≤ budget A B) ∨
    (count A = 10 ∧ count W = 6 ∧ 34 ≤ budget A B) := by
  by_cases bad : (count A = 8 ∧ count W = 17 ∧ 22 ≤ budget A B) ∨
      (count A = 10 ∧ count W = 6 ∧ 34 ≤ budget A B)
  · exact .inr bad
  have a := base_alpha h
  have t := h.triangleFree
  left
  refine ⟨group_slots h hi,?_,?_,?_,?_,?_,?_⟩
  · intro d
    rw [d] at a
    exact ⟨alpha_five t _ a, fun _ => by omega⟩
  · intro d
    rw [d] at a
    exact ⟨alpha_four t _ a,nine h d⟩
  · intro d
    rw [d] at a
    exact ⟨alpha_three t _ a, fun z => Int.le_trans (ten_eight h d z) (by decide),
      ten_seven h d, fun _ => by omega⟩
  · intro d
    rw [d] at a
    exact ⟨alpha_two t _ a,eleven h d⟩
  · intro d
    rw [d] at a
    exact alpha_one t _ a
  · intro d
    rw [d] at a
    exact alpha_zero a

/-- The entries are anchor count, base order, reached count, clipped
sum, selected count, marked singles and bare singles respectively. -/
def Exceptional (d z r : Nat) (w j l p : Int) : Prop :=
  (d = 8 ∧ z = 17 ∧
    ((r = 23 ∧ j = 0 ∧ l = 0 ∧ ((w = 23 ∧ p = 23) ∨ (w = 24 ∧ p = 22))) ∨
      (r = 24 ∧ w = 24 ∧ j = 1 ∧ ((l = 1 ∧ p = 23) ∨ (l = 2 ∧ p = 22))))) ∨
  (d = 10 ∧ z = 6 ∧ r = 34 ∧ w = 34 ∧ j = 0 ∧ l = 0 ∧ p = 34)

theorem failed_floor (h : Local27 G S) (good : Good (inherited G (complement S)) c)
    (sub : ∀ x, A x → S x) (safe : Safe G A) (lo : 8 ≤ count A)
    (bad : score G S A < 5 * floorAt (count A)) :
    ∃ J : V → Set67, (∀ x, A x → ∀ y, J x y → singM G S A x y) ∧
      (∀ x, A x → Independent G (J x)) ∧
      GroupData (comparison G (complement S) c good) A (baseW G S A J) (singB G S A) ∧
      Exceptional (count A) (count (baseW G S A J)) (count (reachY G S A))
        (clipY G S A) (gSum A J) (gSum A (singM G S A)) (gSum A (singB G S A)) := by
  have inc : Sub (comparison G (complement S) c good) G :=
    fun _ _ e => e.2.2.elim (fun b => b.1) (fun m => m.1.1)
  have hi := h.cap _ safe
  obtain ⟨J,chosen,ind,rate,odd⟩ := gather h sub
  have groups := make_groups h sub safe (comparison_ok good) inc chosen ind
  refine ⟨J,chosen,ind,groups,?_⟩
  have q := q_base h chosen
  have zero (K : V → Set67) : 0 ≤ gSum A K := by
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply total_le
    intro x
    unfold keep
    split <;> omega
  have := zero J
  have := zero (singM G S A)
  have := clip_covers G S A
  have := clip_singles G S A
  rw [score_eq] at bad
  rcases caps_or_exception groups hi with tab | ⟨d,z,_⟩ | ⟨d,z,_⟩
  · have := floor_bound (w := clipY G S A) lo hi tab q (by omega)
    omega
  · rw [d] at bad
    change _ < 5 * 576 at bad
    exact .inl ⟨d,z,by omega⟩
  · rw [d] at bad
    change _ < 5 * 828 at bad
    exact .inr ⟨d,z,by omega⟩

/-- Any violation gives one of five numerical rows in every fixed
inherited comparison. No finite-table hypotheses occur here. -/
theorem failed_cut (h : Local27 G S) (good : Good (inherited G (complement S)) c)
    (bad : 10623 < 269*(markedPairs G S - 216) + 257*barePairs G S + 185*shortfall G S) :
    ∃ A J, (∀ x, A x → S x) ∧ Safe G A ∧ score G S A < 5 * floorAt (count A) ∧
      (∀ x, A x → ∀ y, J x y → singM G S A x y) ∧
      (∀ x, A x → Independent G (J x)) ∧
      GroupData (comparison G (complement S) c good) A (baseW G S A J) (singB G S A) ∧
      Exceptional (count A) (count (baseW G S A J)) (count (reachY G S A))
        (clipY G S A) (gSum A J) (gSum A (singM G S A)) (gSum A (singB G S A)) := by
  apply Classical.byContradiction
  intro no
  apply (Int.not_le_of_gt bad)
  apply hall_of_floors h
  intro A sub safe lo
  apply Int.le_of_not_gt
  intro gap
  obtain ⟨J,rest⟩ := failed_floor h good sub safe lo gap
  exact no ⟨A,J,sub,safe,gap,rest⟩

end Erdos151.Order67.LocalHall
