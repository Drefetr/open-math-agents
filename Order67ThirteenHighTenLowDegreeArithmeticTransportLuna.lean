import Order67ThirteenHighTenJointBounds
import Order67ThirteenHighTenLowDegreeArithmeticLuna

/-! Transport the proposed pointwise low-degree certificates into the joint costs
used by the checked rank-ten local-root inequalities. -/
namespace Erdos151.Order67.RankTenLowDegreeLuna

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (effective lows spokes)
open Erdos151.Order67.RankTenJoint
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

lemma row_one_arithmetic {b c ell p : ℕ} (hb : 5 ≤ b) (hc : c ≤ 6)
    (hell : ell ≤ 15) (hp : p ≤ 1)
    (h : 6*b+c+2*ell ≤ 64+2*p) :
    6*(b-5)+3 ≤ (7-c)+2*(15-ell+p) := by omega

lemma row_two_arithmetic {b c ell p : ℕ} (hb : 5 ≤ b) (hc : c ≤ 6)
    (hell : ell ≤ 15) (hp : p ≤ 1)
    (h : 5*b+2*c+ell ≤ 54+p) :
    5*(b-5) ≤ 2*(7-c)+(15-ell+p) := by omega

lemma row_three_arithmetic {b ell p : ℕ} (hb : 5 ≤ b) (hell : ell ≤ 15)
    (hp : p ≤ 1) (h : 3*b+ell ≤ 29+p) :
    3*(b-5)+1 ≤ 15-ell+p := by omega

lemma row_four_arithmetic {b c ell p : ℕ} (hb : 5 ≤ b) (hc : c ≤ 6)
    (hell : ell ≤ 15) (hp : p ≤ 1)
    (h : 6*b+c+2*ell ≤ 61+2*p) :
    6*(b-5)+6 ≤ (7-c)+2*(15-ell+p) := by omega

lemma row_four_degree_arithmetic {b d p : ℕ} (hb : 5 ≤ b) (hd : d ≤ 13)
    (hp : p ≤ 1) (h : 5*b+d ≤ 47+p) :
    5*(b-5) ≤ 9+(13-d+p) := by omega

theorem initial_row_one_sum (hInitial : ∀ x ∈ I ∩ H,
    Initial (bareDegree G x) (spokes G H x) (ordinaryContacts G (lows H) x)
      (G.degree x) (purity G x)) :
    ∀ x ∈ I ∩ H, 5 ≤ bareDegree G x ∧ spokes G H x ≤ 6 ∧
      ordinaryContacts G (lows H) x ≤ 15 ∧
      6*bareDegree G x+spokes G H x+2*ordinaryContacts G (lows H) x ≤ 64+2*purity G x := by
  intro x hx
  have h := hInitial x hx
  have hb : 5 ≤ bareDegree G x := by
    unfold Initial at h
    omega
  have hc : spokes G H x ≤ 6 := by
    unfold Initial at h
    omega
  have he : ordinaryContacts G (lows H) x ≤ 15 := by
    unfold Initial at h
    omega
  have hp : purity G x ≤ 1 := by simp [purity]; split_ifs <;> omega
  have hr := first_row h
  exact ⟨hb,hc,he,hr⟩

theorem initial_row_two_sum (hInitial : ∀ x ∈ I ∩ H,
    Initial (bareDegree G x) (spokes G H x) (ordinaryContacts G (lows H) x)
      (G.degree x) (purity G x))
    (h86 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → spokes G H x ≤ 5)
    (h85 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → spokes G H x = 5 → 1 ≤ purity G x) :
    ∀ x ∈ I ∩ H, 5 ≤ bareDegree G x ∧ spokes G H x ≤ 6 ∧
      ordinaryContacts G (lows H) x ≤ 15 ∧
      5*bareDegree G x+2*spokes G H x+ordinaryContacts G (lows H) x ≤ 54+purity G x := by
  intro x hx
  have h := hInitial x hx
  have hb : 5 ≤ bareDegree G x := by unfold Initial at h; omega
  have hc : spokes G H x ≤ 6 := by unfold Initial at h; omega
  have he : ordinaryContacts G (lows H) x ≤ 15 := by unfold Initial at h; omega
  have hp : purity G x ≤ 1 := by simp [purity]; split_ifs <;> omega
  have hr := second_row h (h86 x hx) (h85 x hx)
  exact ⟨hb,hc,he,hr⟩

theorem initial_row_three_sum (hInitial : ∀ x ∈ I ∩ H,
    Initial (bareDegree G x) (spokes G H x) (ordinaryContacts G (lows H) x)
      (G.degree x) (purity G x))
    (h86 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → spokes G H x ≤ 5)
    (h8 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → G.degree x ≤ 10)
    (h84 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → spokes G H x = 4 → ordinaryContacts G (lows H) x ≤ 4)
    (h7 : ∀ x ∈ I ∩ H, bareDegree G x = 7 → G.degree x ≤ 12) :
    ∀ x ∈ I ∩ H, 5 ≤ bareDegree G x ∧ ordinaryContacts G (lows H) x ≤ 15 ∧
      3*bareDegree G x+ordinaryContacts G (lows H) x ≤ 29+purity G x := by
  intro x hx
  have h := hInitial x hx
  have hb : 5 ≤ bareDegree G x := by unfold Initial at h; omega
  have he : ordinaryContacts G (lows H) x ≤ 15 := by unfold Initial at h; omega
  have hp : purity G x ≤ 1 := by simp [purity]; split_ifs <;> omega
  have hr := third_row h (h86 x hx) (h8 x hx) (h84 x hx) (h7 x hx)
  exact ⟨hb,he,hr⟩

theorem initial_row_four_sum (hInitial : ∀ x ∈ I ∩ H,
    Initial (bareDegree G x) (spokes G H x) (ordinaryContacts G (lows H) x)
      (G.degree x) (purity G x))
    (h86 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → spokes G H x ≤ 5)
    (h8 : ∀ x ∈ I ∩ H, bareDegree G x = 8 →
      G.degree x = 8 ∧ ordinaryContacts G (lows H) x = spokes G H x ∧ 1 ≤ purity G x)
    (h7 : ∀ x ∈ I ∩ H, bareDegree G x = 7 → G.degree x ≤ 12) :
    ∀ x ∈ I ∩ H, 5 ≤ bareDegree G x ∧ spokes G H x ≤ 6 ∧
      ordinaryContacts G (lows H) x ≤ 15 ∧
      6*bareDegree G x+spokes G H x+2*ordinaryContacts G (lows H) x ≤ 61+2*purity G x ∧
      5*bareDegree G x+G.degree x ≤ 47+purity G x := by
  intro x hx
  have h := hInitial x hx
  have hb : 5 ≤ bareDegree G x := by unfold Initial at h; omega
  have hc : spokes G H x ≤ 6 := by unfold Initial at h; omega
  have he : ordinaryContacts G (lows H) x ≤ 15 := by unfold Initial at h; omega
  have hp : purity G x ≤ 1 := by simp [purity]; split_ifs <;> omega
  have hr1 := fourth_row h (h86 x hx) (h8 x hx) (h7 x hx)
  exact ⟨hb,hc,he,hr1.1,hr1.2⟩

theorem row_one_sum {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hHigh : ∀ x ∈ I ∩ H, 5 ≤ bareDegree G x)
    (hSpoke : ∀ x ∈ I ∩ H, spokes G H x ≤ 6)
    (hLow : ∀ x ∈ I ∩ H, ordinaryContacts G (lows H) x ≤ 15)
    (hPoint : ∀ x ∈ I ∩ H,
      6*bareDegree G x + spokes G H x + 2*ordinaryContacts G (lows H) x ≤
        64+2*purity G x) :
    6*gradeBonus G H I + 3*(I ∩ H).card ≤
      spokeDeficit G H I + 2*lowCost G H I := by
  let S := I ∩ H
  have hEach (x : Fin 67) (hx : x ∈ S) :
      6*(bareDegree G x-5)+3 ≤ (7-spokes G H x)+
        2*(15-ordinaryContacts G (lows H) x+purity G x) := by
    exact row_one_arithmetic (hHigh x hx) (hSpoke x hx) (hLow x hx)
      (by simp [purity]; split_ifs <;> omega) (hPoint x hx)
  have hsum := sum_le_sum hEach
  have hleft : (∑ x ∈ S, (6*(bareDegree G x-5)+3)) =
      6*gradeBonus G H I+3*S.card := by
    simp [gradeBonus,S,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,Nat.mul_comm]
  have hright : (∑ x ∈ S, ((7-spokes G H x)+
      2*(15-ordinaryContacts G (lows H) x+purity G x))) =
      spokeDeficit G H I+2*lowCost G H I := by
    simp [spokeDeficit,lowCost,S,sum_add_distrib,← mul_sum]
  rw [hleft,hright] at hsum
  simpa [S] using hsum

theorem row_two_sum {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hHigh : ∀ x ∈ I ∩ H, 5 ≤ bareDegree G x)
    (hSpoke : ∀ x ∈ I ∩ H, spokes G H x ≤ 6)
    (hLow : ∀ x ∈ I ∩ H, ordinaryContacts G (lows H) x ≤ 15)
    (hPoint : ∀ x ∈ I ∩ H,
      5*bareDegree G x + 2*spokes G H x + ordinaryContacts G (lows H) x ≤
        54+purity G x) :
    5*gradeBonus G H I ≤ 2*spokeDeficit G H I + lowCost G H I := by
  let S := I ∩ H
  have hEach (x : Fin 67) (hx : x ∈ S) :
      5*(bareDegree G x-5) ≤ 2*(7-spokes G H x)+
        (15-ordinaryContacts G (lows H) x+purity G x) := by
    exact row_two_arithmetic (hHigh x hx) (hSpoke x hx) (hLow x hx)
      (by simp [purity]; split_ifs <;> omega) (hPoint x hx)
  have hsum := sum_le_sum hEach
  have hleft : (∑ x ∈ S, 5*(bareDegree G x-5)) = 5*gradeBonus G H I := by
    simp [gradeBonus,S,← mul_sum]
  have hright : (∑ x ∈ S, (2*(7-spokes G H x)+
      (15-ordinaryContacts G (lows H) x+purity G x))) =
      2*spokeDeficit G H I+lowCost G H I := by
    simp [spokeDeficit,lowCost,S,sum_add_distrib,← mul_sum]
  rw [hleft,hright] at hsum
  exact hsum

theorem row_three_sum {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hHigh : ∀ x ∈ I ∩ H, 5 ≤ bareDegree G x)
    (hLow : ∀ x ∈ I ∩ H, ordinaryContacts G (lows H) x ≤ 15)
    (hPoint : ∀ x ∈ I ∩ H,
      3*bareDegree G x+ordinaryContacts G (lows H) x ≤ 29+purity G x) :
    3*gradeBonus G H I+(I ∩ H).card ≤ lowCost G H I := by
  let S := I ∩ H
  have hEach (x : Fin 67) (hx : x ∈ S) :
      3*(bareDegree G x-5)+1 ≤ 15-ordinaryContacts G (lows H) x+purity G x := by
    exact row_three_arithmetic (hHigh x hx) (hLow x hx)
      (by simp [purity]; split_ifs <;> omega) (hPoint x hx)
  have hsum := sum_le_sum hEach
  have hleft : (∑ x ∈ S, (3*(bareDegree G x-5)+1)) =
      3*gradeBonus G H I+S.card := by
    simp [gradeBonus,S,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,Nat.mul_comm]
  have hright : (∑ x ∈ S, (15-ordinaryContacts G (lows H) x+purity G x)) =
      lowCost G H I := by
    simp [lowCost,S]
  rw [hleft,hright] at hsum
  simpa [S] using hsum

theorem row_four_sum {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hHigh : ∀ x ∈ I ∩ H, 5 ≤ bareDegree G x)
    (hSpoke : ∀ x ∈ I ∩ H, spokes G H x ≤ 6)
    (hLow : ∀ x ∈ I ∩ H, ordinaryContacts G (lows H) x ≤ 15)
    (hPoint : ∀ x ∈ I ∩ H,
      6*bareDegree G x+spokes G H x+2*ordinaryContacts G (lows H) x ≤
        61+2*purity G x) :
    6*gradeBonus G H I+6*(I ∩ H).card ≤
      spokeDeficit G H I+2*lowCost G H I := by
  let S := I ∩ H
  have hEach (x : Fin 67) (hx : x ∈ S) :
      6*(bareDegree G x-5)+6 ≤ (7-spokes G H x)+
        2*(15-ordinaryContacts G (lows H) x+purity G x) := by
    exact row_four_arithmetic (hHigh x hx) (hSpoke x hx) (hLow x hx)
      (by simp [purity]; split_ifs <;> omega) (hPoint x hx)
  have hsum := sum_le_sum hEach
  have hleft : (∑ x ∈ S, (6*(bareDegree G x-5)+6)) =
      6*gradeBonus G H I+6*S.card := by
    simp [gradeBonus,S,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,Nat.mul_comm]
  have hright : (∑ x ∈ S, ((7-spokes G H x)+
      2*(15-ordinaryContacts G (lows H) x+purity G x))) =
      spokeDeficit G H I+2*lowCost G H I := by
    simp [spokeDeficit,lowCost,S,sum_add_distrib,← mul_sum]
  rw [hleft,hright] at hsum
  simpa [S] using hsum

theorem row_four_degree_sum {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hHigh : ∀ x ∈ I ∩ H, 5 ≤ bareDegree G x)
    (hDegree : ∀ x ∈ I ∩ H, G.degree x ≤ 13)
    (hPoint : ∀ x ∈ I ∩ H,
      5*bareDegree G x+G.degree x ≤ 47+purity G x) :
    5*gradeBonus G H I ≤ 9*(I ∩ H).card+ordinaryCost G H I := by
  let S := I ∩ H
  have hEach (x : Fin 67) (hx : x ∈ S) :
      5*(bareDegree G x-5) ≤ 9+(13-G.degree x+purity G x) := by
    exact row_four_degree_arithmetic (hHigh x hx) (hDegree x hx)
      (by simp [purity]; split_ifs <;> omega) (hPoint x hx)
  have hsum := sum_le_sum hEach
  have hleft : (∑ x ∈ S, 5*(bareDegree G x-5)) = 5*gradeBonus G H I := by
    simp [gradeBonus,S,← mul_sum]
  have hright : (∑ x ∈ S, (9+(13-G.degree x+purity G x))) =
      9*S.card+ordinaryCost G H I := by
    simp [ordinaryCost,S,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm]
  rw [hleft,hright] at hsum
  simpa [S,Nat.add_comm] using hsum

theorem initial_row_one_aggregate (hInitial : ∀ x ∈ I ∩ H,
    Initial (bareDegree G x) (spokes G H x) (ordinaryContacts G (lows H) x)
      (G.degree x) (purity G x)) :
    6*gradeBonus G H I+3*(I ∩ H).card ≤ spokeDeficit G H I+2*lowCost G H I := by
  have hr := initial_row_one_sum hInitial
  exact row_one_sum (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2.1)
    (fun x hx => (hr x hx).2.2.1) (fun x hx => (hr x hx).2.2.2)

theorem initial_row_two_aggregate (hInitial : ∀ x ∈ I ∩ H,
    Initial (bareDegree G x) (spokes G H x) (ordinaryContacts G (lows H) x)
      (G.degree x) (purity G x))
    (h86 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → spokes G H x ≤ 5)
    (h85 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → spokes G H x = 5 → 1 ≤ purity G x) :
    5*gradeBonus G H I ≤ 2*spokeDeficit G H I+lowCost G H I := by
  have hr := initial_row_two_sum hInitial h86 h85
  exact row_two_sum (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2.1)
    (fun x hx => (hr x hx).2.2.1) (fun x hx => (hr x hx).2.2.2)

theorem initial_row_three_aggregate (hInitial : ∀ x ∈ I ∩ H,
    Initial (bareDegree G x) (spokes G H x) (ordinaryContacts G (lows H) x)
      (G.degree x) (purity G x))
    (h86 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → spokes G H x ≤ 5)
    (h8 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → G.degree x ≤ 10)
    (h84 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → spokes G H x = 4 → ordinaryContacts G (lows H) x ≤ 4)
    (h7 : ∀ x ∈ I ∩ H, bareDegree G x = 7 → G.degree x ≤ 12) :
    3*gradeBonus G H I+(I ∩ H).card ≤ lowCost G H I := by
  have hr := initial_row_three_sum hInitial h86 h8 h84 h7
  exact row_three_sum (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2.1)
    (fun x hx => (hr x hx).2.2)

theorem initial_row_four_aggregate (hInitial : ∀ x ∈ I ∩ H,
    Initial (bareDegree G x) (spokes G H x) (ordinaryContacts G (lows H) x)
      (G.degree x) (purity G x))
    (h86 : ∀ x ∈ I ∩ H, bareDegree G x = 8 → spokes G H x ≤ 5)
    (h8 : ∀ x ∈ I ∩ H, bareDegree G x = 8 →
      G.degree x = 8 ∧ ordinaryContacts G (lows H) x = spokes G H x ∧ 1 ≤ purity G x)
    (h7 : ∀ x ∈ I ∩ H, bareDegree G x = 7 → G.degree x ≤ 12) :
    6*gradeBonus G H I+6*(I ∩ H).card ≤ spokeDeficit G H I+2*lowCost G H I ∧
    5*gradeBonus G H I ≤ 9*(I ∩ H).card+ordinaryCost G H I := by
  have hr := initial_row_four_sum hInitial h86 h8 h7
  have hDegreeCap : ∀ x ∈ I ∩ H, G.degree x ≤ 13 := by
    intro x hx
    have hi := hInitial x hx
    unfold Initial at hi
    omega
  have hDegree := row_four_degree_sum (fun x hx => (hr x hx).1)
    hDegreeCap (fun x hx => (hr x hx).2.2.2.2)
  have hBare := row_four_sum (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2.1)
    (fun x hx => (hr x hx).2.2.1) (fun x hx => (hr x hx).2.2.2.1)
  exact ⟨hBare,hDegree⟩

theorem ten_root_eight_impossible (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hSpoke : ∀ x ∈ I ∩ H, spokes G H x ≤ 6)
    (hLow : ∀ x ∈ I ∩ H, ordinaryContacts G (lows H) x ≤ 15)
    (hRow : ∀ x ∈ I ∩ H,
      6*bareDegree G x+spokes G H x+2*ordinaryContacts G (lows H) x ≤ 64+2*purity G x)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    {x : Fin 67} (hx : x ∈ H \ I) (hKeep : 8 ≤ bareContacts G I x)
    (hRetain : 8 ≤ (I ∩ H).card+bareContacts G (I \ H) x) : False := by
  have hf : 5*I.card+13 ≤ effective G I := by
    have h := (local_nine_or_ten_floors ctx hI hLocal).2 hI10
    omega
  obtain ⟨hA,hB,hC,_⟩ := simple_root_bounds ctx hH hAlpha hHigh hI hLocal hx hf
    hKeep (Nat.le_refl _)
  have hA' : 19 ≤ gradeBonus G H I := by omega
  have hB' : spokeDeficit G H I+bareContacts G (I \ H) x ≤ 13 := by omega
  have hC' : lowCost G H I+bareContacts G (I \ H) x ≤ 62 := by omega
  have hSum := row_one_sum (fun y hy => hHigh y (mem_inter.mp hy).2)
    (fun y hy => hSpoke y hy) hLow hRow
  exact RankTenLowDegreeLuna.no_ten_eight hA' hB' hC' hRetain hSum

theorem ten_root_seven_impossible (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hSpoke : ∀ x ∈ I ∩ H, spokes G H x ≤ 6)
    (hLow : ∀ x ∈ I ∩ H, ordinaryContacts G (lows H) x ≤ 15)
    (hRow : ∀ x ∈ I ∩ H,
      5*bareDegree G x+2*spokes G H x+ordinaryContacts G (lows H) x ≤ 54+purity G x)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    {x : Fin 67} (hx : x ∈ H \ I) (hKeep : 7 ≤ bareContacts G I x) : False := by
  have hf : 5*I.card+13 ≤ effective G I := by
    have h := (local_nine_or_ten_floors ctx hI hLocal).2 hI10
    omega
  obtain ⟨hA,hB,hC,_⟩ := simple_root_bounds ctx hH hAlpha hHigh hI hLocal hx hf
    hKeep (Nat.le_refl _)
  have hA' : 18 ≤ gradeBonus G H I := by omega
  have hB' : spokeDeficit G H I+bareContacts G (I \ H) x ≤ 13 := by omega
  have hC' : lowCost G H I+bareContacts G (I \ H) x ≤ 62 := by omega
  have hSum := row_two_sum (fun y hy => hHigh y (mem_inter.mp hy).2) hSpoke hLow hRow
  exact RankTenLowDegreeLuna.no_ten_seven hA' hB' hC' hSum

theorem nine_root_eight_impossible (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hLow : ∀ x ∈ I ∩ H, ordinaryContacts G (lows H) x ≤ 15)
    (hRow : ∀ x ∈ I ∩ H,
      3*bareDegree G x+ordinaryContacts G (lows H) x ≤ 29+purity G x)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI9 : I.card = 9)
    {x : Fin 67} (hx : x ∈ H \ I) (hKeep : 8 ≤ bareContacts G I x)
    (hRetain : 8 ≤ (I ∩ H).card+bareContacts G (I \ H) x) : False := by
  have hf : 5*I.card+7 ≤ effective G I := by
    have h := (local_nine_or_ten_floors ctx hI hLocal).1 hI9
    omega
  obtain ⟨hA,hB,hC,_⟩ := simple_root_bounds ctx hH hAlpha hHigh hI hLocal hx hf
    hKeep (Nat.le_refl _)
  have hA' : 13 ≤ gradeBonus G H I := by omega
  have hC' : lowCost G H I+bareContacts G (I \ H) x ≤ 45 := by omega
  have hSum := row_three_sum (fun y hy => hHigh y (mem_inter.mp hy).2) hLow hRow
  exact RankTenLowDegreeLuna.no_local_nine_eight hA' hC' hRetain hSum

theorem ten_root_six_impossible (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hSpoke : ∀ x ∈ I ∩ H, spokes G H x ≤ 6)
    (hLow : ∀ x ∈ I ∩ H, ordinaryContacts G (lows H) x ≤ 15)
    (hRow : ∀ x ∈ I ∩ H,
      6*bareDegree G x+spokes G H x+2*ordinaryContacts G (lows H) x ≤ 61+2*purity G x)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    {x : Fin 67} (hx : x ∈ H \ I) (hKeep : 6 ≤ bareContacts G I x) : False := by
  have hf : 5*I.card+13 ≤ effective G I := by
    have h := (local_nine_or_ten_floors ctx hI hLocal).2 hI10
    omega
  obtain ⟨hA,hB,hC,_⟩ := simple_root_bounds ctx hH hAlpha hHigh hI hLocal hx hf
    hKeep (Nat.le_refl _)
  have hA' : 17 ≤ gradeBonus G H I := by omega
  have hB' : spokeDeficit G H I+bareContacts G (I \ H) x ≤ 13 := by omega
  have hC' : lowCost G H I+bareContacts G (I \ H) x ≤ 62 := by omega
  have hCap : gradeBonus G H I ≤ 3*(I ∩ H).card := by
    unfold gradeBonus
    calc
      _ ≤ ∑ y ∈ I ∩ H, (3 : ℕ) := sum_le_sum (fun y hy => by
        have hyH := (mem_inter.mp hy).2
        have hy5 := hHigh y hyH
        have hy8 := hGrade y hyH
        omega)
      _ = 3*(I ∩ H).card := by rw [sum_const,smul_eq_mul]; omega
  have hSum := row_four_sum (fun y hy => hHigh y (mem_inter.mp hy).2) hSpoke hLow hRow
  exact RankTenLowDegreeLuna.no_ten_six hA' hCap hB' hC' hSum

theorem nine_root_seven_impossible (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hDegree : ∀ x ∈ I ∩ H, G.degree x ≤ 13)
    (hSpoke : ∀ x ∈ I ∩ H, spokes G H x ≤ 6)
    (hLow : ∀ x ∈ I ∩ H, ordinaryContacts G (lows H) x ≤ 15)
    (hRow : ∀ x ∈ I ∩ H,
      6*bareDegree G x+spokes G H x+2*ordinaryContacts G (lows H) x ≤ 61+2*purity G x)
    (hDegreeRow : ∀ x ∈ I ∩ H, 5*bareDegree G x+G.degree x ≤ 47+purity G x)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI9 : I.card = 9)
    {x : Fin 67} (hx : x ∈ H \ I) (hKeep : 7 ≤ bareContacts G I x)
    (hRetain : 7 ≤ (I ∩ H).card+bareContacts G (I \ H) x) : False := by
  have hf : 5*I.card+7 ≤ effective G I := by
    have h := (local_nine_or_ten_floors ctx hI hLocal).1 hI9
    omega
  obtain ⟨hA,hB,hC,hD⟩ := simple_root_bounds ctx hH hAlpha hHigh hI hLocal hx hf
    hKeep (Nat.le_refl _)
  have hA' : 12 ≤ gradeBonus G H I := by omega
  have hB' : spokeDeficit G H I+bareContacts G (I \ H) x ≤ 19 := by omega
  have hC' : lowCost G H I+bareContacts G (I \ H) x ≤ 45 := by omega
  have hD' : ordinaryCost G H I ≤ 14 := by omega
  have hSum := row_four_sum (fun y hy => hHigh y (mem_inter.mp hy).2) hSpoke hLow hRow
  have hSumDegree := row_four_degree_sum
    (fun y hy => hHigh y (mem_inter.mp hy).2) hDegree hDegreeRow
  exact RankTenLowDegreeLuna.no_local_nine_seven hA' hB' hC' hD' hRetain hSum hSumDegree

end Erdos151.Order67.RankTenLowDegreeLuna
