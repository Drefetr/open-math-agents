import order67_lean.master.BigProfile125

/-! At a large centre, an unusually large codegree forces a heavy
position to survive a failed prescription. The survivor saves part
of the common-neighbour allowance at this same centre. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 PathRank
open Price20 (heavy)
open scoped Classical
variable {Q : Host} {x : V}

private def bound (d j : Nat) : Int := if 10 ≤ j then upper (min d j) else 0

private theorem bill_total (k : K4Free Q) (m : Minimal Q) (top : ∀ i, degree Q i ≤ 12)
    (x : V) : neighbours Q (fun y => bound (degree Q x) (degree Q y)) x =
      raw (degree Q x) (counts Q x 10) (counts Q x 11) (counts Q x 12) := by
  rw [evaluate k m top x (bound (degree Q x))]
  simp only [raw,bound,show ¬ 10 ≤ (8:Nat) by decide,show ¬ 10 ≤ (9:Nat) by decide,
    if_false,show 10 ≤ (10:Nat) by decide,show 10 ≤ (11:Nat) by decide,
    show 10 ≤ (12:Nat) by decide,if_true,Int.zero_mul,Int.zero_add,Int.mul_comm]

private theorem both (k : K4Free Q) (m : Minimal Q) {y : V} (e : Q.adj x y) :
    (joint Q x y (fun _ => True) : Int) ≤ upper (min (degree Q x) (degree Q y)) := by
  have a := link_gap k m e
  have b := link_gap k m (Q.symm e)
  have one : joint Q x y (fun _ => True) = into Q (Q.adj x) y := by
    simp only [joint,into,and_true]
  have two : joint Q x y (fun _ => True) = into Q (Q.adj y) x := by
    rw [joint_swap]
    simp only [joint,into,and_true]
  unfold upper
  omega

private theorem raw_bound (k : K4Free Q) (m : Minimal Q) (top : ∀ i, degree Q i ≤ 12)
    (x : V) : near Q x ≤ raw (degree Q x) (counts Q x 10) (counts Q x 11) (counts Q x 12) := by
  rw [← bill_total k m top]
  try unfold near neighbours
  apply total_le
  intro i
  by_cases e : Q.adj x i
  · by_cases big : 10 ≤ degree Q i
    · simpa only [bound,keep,if_pos e,if_pos big] using both k m e
    simp [bound,keep,big]
  simp [keep,e]

private theorem exists_pos {i : V} (e : Q.adj x i) : 0 < counts Q x (degree Q i) := by
  have b : count (fun j => j = i) ≤ counts Q x (degree Q i) :=
    count_mono fun _ eq => eq.symm ▸ (show Q.adj x i ∧ degree Q i = degree Q i from ⟨e,rfl⟩)
  rw [count_singleton] at b
  omega

theorem near_le (a : Local) (k : K4Free Q) (m : Minimal Q)
    (M : edges Q ≤ 125) (top : ∀ i, degree Q i ≤ 12) (d : 10 ≤ degree Q x) :
    near Q x ≤ ceiling (degree Q x) (counts Q x 8) (counts Q x 9)
      (counts Q x 10) (counts Q x 11) (counts Q x 12) := by
  unfold ceiling
  simp only [← count_heavy]
  split
  case isFalse => exact raw_bound k m top x
  rename_i cond
  by_cases high : ∃ i, heavy Q x i ∧
      degree Q x + count (heavy Q x) < into Q (Q.adj x) i + 10
  · obtain ⟨i,hi,large⟩ := high
    obtain ⟨S,pos,sz,sub,price⟩ := survivor38 a k m (by omega) top d hi large
    obtain ⟨j,sj⟩ : ∃ j, S j := by
      by_contra no
      exact (Nat.ne_of_gt pos) (count_empty (fun i h => no ⟨i,h⟩))
    have hj := (sub j sj).1
    obtain ⟨xj,light⟩ := hj
    have good := exists_pos xj
    have big : 10 ≤ degree Q j := by
      have := WitnessCore.minimum_degree k m (show support Q j from ⟨_,Q.symm xj⟩)
      by_contra bad
      rw [show degree Q j = 9 by omega] at good
      omega
    have lastj : degree Q j ≤ last (counts Q x 11) (counts Q x 12) := by
      have := top j
      unfold last
      rcases (show degree Q j = 10 ∨ degree Q j = 11 ∨ degree Q j = 12 by omega) with h|h|h
      · split <;> (repeat' split) <;> omega
      · rw [h] at good
        split <;> omega
      rw [h] at good
      split <;> omega
    apply le_trans _ (le_max_right _ _)
    rw [← bill_total k m top]
    let s := saving (degree Q x) (count (heavy Q x)) (counts Q x 11) (counts Q x 12)
    have saved : (joint Q x j (fun _ => True) : Int) + s ≤ upper (min (degree Q x) (degree Q j)) := by
      have := price j sj
      have eq : joint Q x j (fun _ => True) = into Q (Q.adj x) j := by simp only [joint,into,and_true]
      unfold upper s saving
      omega
    have eq : s = Exterior41.total (fun y => keep (y = j) s) := by
      rw [total_keep,count_singleton]; simp
    apply le_sub_iff_add_le.mpr
    change near Q x + s ≤ _
    rw [eq,near,neighbours,neighbours,← total_add]
    apply total_le
    intro y
    by_cases jy : y = j
    · subst y
      simpa only [keep,bound,if_pos xj,if_pos big,if_true] using saved
    by_cases xy : Q.adj x y
    · by_cases ten : 10 ≤ degree Q y
      · simpa only [keep,bound,if_pos xy,if_pos ten,if_neg jy,Int.add_zero] using both k m xy
      simp [keep,bound,ten,jy]
    simp [keep,xy,jy]
  apply le_trans _ (le_max_left _ _)
  rw [Int.mul_comm,← total_keep]
  try unfold near neighbours
  apply total_le
  intro y
  by_cases xy : Q.adj x y
  · by_cases ten : 10 ≤ degree Q y
    · have hy : heavy Q x y := ⟨xy,by omega⟩
      have cap := Nat.le_of_not_gt (show ¬ degree Q x + count (heavy Q x) <
          into Q (Q.adj x) y + 10 from fun h => high ⟨y,hy,h⟩)
      have eq : joint Q x y (fun _ => True) = into Q (Q.adj x) y := by simp only [joint,into,and_true]
      simp only [keep,if_pos xy,if_pos ten,if_pos hy]
      omega
    simp only [keep,if_neg ten,if_pos xy]
    split <;> omega
  simp [keep,xy,heavy]

end Erdos151.Order67.Master.Price125
