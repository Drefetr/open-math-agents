import GeneralCap15Shortcut
import GeneralWalkRank
import GeneralCap15Witness
import GeneralCap15Endpoint
import GeneralCap15Prices

/-!
# Direct exclusion at literal safe-set cap fifteen

This argument requires neither a value of H nor any signing, retention,
scalar contact or conditional comparison certificate. It uses the
weighted walk, two directed incidence bounds, triangle rank and mixed
comparison estimates. The Ramsey function enters only in the corollaries.
-/
namespace Erdos151.GeneralLower.PaidDeletion

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

variable {n : Nat} {G Q : SimpleGraph (Fin n)}

namespace Direct15

open DirectBand

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem bill_eq {d b : Nat} (hd : d ≤ 15) (hb : b ≤ d) :
    bill d b = repairEnvelopeAt 15 d b := by
  have test : ((List.range 16).all fun i => (List.range (i+1)).all fun j =>
      decide (bill i j = repairEnvelopeAt 15 i j)) = true := by decide +kernel
  have row := List.all_eq_true.mp test d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row b (List.mem_range.mpr (by omega)))

theorem covers : Covers 15 bill := fun _ _ hd hb => le_of_eq (bill_eq hd hb).symm

/-- Ten deletions or fewer. For greater length both live energy and
triangle surplus would be at least 94. -/
theorem length_bound (lo : 95 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 15)
    {k : Nat} (size : 24+k ≤ supportSize G) (energy : 14+8*(k : Int) ≤ exc (J G))
    (tri : 8*(supportSize G : Int) + (14+8*k) ≤
      2*(insideTriangles G (activeSet G)).card) : k ≤ 9 := by
  by_contra! long
  have large : 34 ≤ supportSize G := by omega
  have credit := mul_le_mul_of_nonneg_left (show (34 : Int) ≤ supportSize G by omega)
    (show (0 : Int) ≤ n-95 by omega)
  have n0 : (95 : Int) ≤ n := by omega
  by_cases big : 44 ≤ supportSize G
  · have est := energy44.bound covers energy44_checked h4 cap tri big
    norm_num [energy44] at est
    linarith only [est,credit,n0,energy,show (10 : Int) ≤ k by omega,
      show (44 : Int) ≤ supportSize G by omega]
  have est := energy34.bound covers energy34_checked h4 cap tri large
  norm_num [energy34] at est
  linarith only [est,credit,n0,energy,show (10 : Int) ≤ k by omega,
    show (supportSize G : Int) ≤ 43 by omega]

/-- The last support row proves the right slope for all larger supports.
The reserve coefficient left after cancelling width is nonnegative. -/
def marginTest (s k : Nat) : Bool :=
  let p := price s
  let l := 24+(k : Int)
  let X := l*scale k
  let Y := 2*(k+1)*(scale k+gap k)
  let extra := X*p.reserve - Y*p.width
  let E := 14+8*(k : Int)
  decide (24+k ≤ s →
    p.lo ≤ s ∧ 0 < p.width ∧ 0 ≤ X ∧ scale k*p.ic ≤ p.width*rise k ∧
    0 ≤ 2*extra + X*p.energy + 2*p.width*l*gap k ∧ 0 ≤ extra ∧
    (s = 39 → X*(p.ac-p.ic) ≤ p.width*slope k) ∧
    X*(95*p.ic + (p.ac-p.ic)*s - p.roots*(3*E)) <
      p.width*(target k + slope k*s) + (2*extra+X*p.energy+2*p.width*l*gap k)*E)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem margins_checked : ((List.range 16).all fun j => (List.range 10).all fun k =>
    marginTest (24+j) k) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem width_upper (lo : 95 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 15)
    {k : Nat} (size : 24+k ≤ supportSize G) (length : k ≤ 9)
    (energy : 14+8*(k : Int) ≤ exc (J G))
    (tri : 8*(supportSize G : Int) + (14+8*k) ≤
      2*(insideTriangles G (activeSet G)).card) :
    (24+(k : Int))*scale k*graphWidth G +
        2*(k+1)*(scale k+gap k)*reserve 15 G univ <
      target k + slope k*supportSize G + (24+(k : Int))*(2*gap k*exc (J G) +
        rise k*((n : Int)-95)) := by
  let s := min (supportSize G) 39
  have small : 24+k ≤ s := by dsimp [s]; omega
  have check := List.all_eq_true.mp margins_checked (s-24)
    (List.mem_range.mpr (by dsimp [s]; omega))
  rw [Nat.add_sub_of_le (show 24 ≤ s by omega)] at check
  have h := List.all_eq_true.mp check k (List.mem_range.mpr (by omega))
  let p := price s
  let l := 24+(k : Int)
  let X := l*scale k
  obtain ⟨start,wp,x0,ic,coeff,extra,last,strict⟩ := of_decide_eq_true h small
  have sign : 0 ≤ p.roots :=
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (price_checked s)).1).1
  have roots : p.roots*(3*(14+8*(k : Int))) ≤
      p.roots*(3*(14+8*k)+4*((n : Int)-95)*supportSize G) := by
    apply mul_le_mul_of_nonneg_left _ sign
    have add : 0 ≤ 4*((n : Int)-95)*supportSize G := mul_nonneg (by omega) (by omega)
    omega
  have live : X*(p.ac-p.ic)*((supportSize G : Int)-s) ≤
      p.width*slope k*((supportSize G : Int)-s) := by
    by_cases sub : supportSize G ≤ 39
    · rw [show s = supportSize G from min_eq_left sub,sub_self,mul_zero,mul_zero]
    have top : s = 39 := min_eq_right (by omega)
    exact mul_le_mul_of_nonneg_right (last top) (by omega)
  have growth := mul_le_mul_of_nonneg_right ic
    (show 0 ≤ l*((n : Int)-95) from mul_nonneg (show 0 ≤ l by dsimp [l]; omega) (by omega))
  have est := p.bound covers (price_checked s) h4 cap tri (start.trans (min_le_left ..))
  norm_num only [Nat.cast_ofNat] at est
  have combined : p.width*graphWidth G + p.reserve*reserve 15 G univ + p.energy*exc (J G) ≤
      n*p.ic + (p.ac-p.ic)*supportSize G - p.roots*(3*(14+8*(k : Int))) := by
    linarith only [est,roots]
  have twice : 2*exc (J G) ≤ reserve 15 G univ := by
    rw [← energy_root]
    exact reserve_energy h4 cap
  have high := mul_le_mul_of_nonneg_left combined x0
  have full := mul_le_mul_of_nonneg_left twice extra
  have correction := mul_le_mul_of_nonneg_left energy coeff
  apply (mul_lt_mul_iff_right₀ wp).mp
  dsimp only [X,l,p] at high live growth
  linarith only [strict,high,full,correction,live,growth]

theorem exclude (lo : 95 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 15)
    (bad : ¬ Colourable G) : False := by
  by_cases big : 101 ≤ n
  · exact no_cap15_of_101_le big h4 cap
  have floor : ∀ Q, Witness G Q → 14 ≤ exc Q := fun _ w => excess_floor_cap15 lo h4 cap w
  obtain ⟨k,P,p,a,w,good,size,en,paid⟩ := weighted_walk h4 cap (by decide : 0 < 24)
    (order_floor_cap15 lo h4 cap) (by decide : (8:Int) ≤ 14) floor bad
  have tri := walk_triangle_rank h4 w floor
  have length := length_bound lo h4 cap size en tri
  change bonus 24 14 k ≤ (24+(k : Int))*(p-44*(k+1)) + 2*(k+1)*reserve 15 G univ at paid
  exact (not_lt_of_ge (endpoint_lower lo (by omega) h4 cap length w good paid))
    (width_upper lo h4 cap size length en tri)

end Direct15

/-- At or above 95, every K₄-free graph of literal safe cap 15 has a
good colouring of the ambient marked graph. -/
theorem colourable_of_cap15 (lo : 95 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 15) : Colourable G :=
  Classical.byContradiction (Direct15.exclude lo h4 cap)

theorem no_witness_of_cap15 (lo : 95 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 15) (Q : SimpleGraph (Fin n)) : ¬ Witness G Q := by
  intro w
  obtain ⟨c,sym,good⟩ := colourable_of_cap15 lo h4 cap
  exact w.2.1 ⟨c,sym,fun x y z xy yz zx => good x y z (w.1 xy) (w.1 yz) (w.1 zx)⟩

/-- At order 100 even one comparison side would require 1,100
unordered edges, whereas the degree cap allows only 750. -/
theorem no_cap15_of_100_le (lo : 100 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 15 := by
  refine NonNeighbours.lift_exclusion lo ?_ h4
  intro F free cap
  obtain ⟨c,sym,ok⟩ := colourable_of_cap15 (by decide) free cap
  have good : GoodColouring (restrict (markedGraph F) univ) c :=
    ⟨sym,fun x y z xy yz zx => ok x y z xy.1 yz.1 zx.1⟩
  let D := side (untrimmed good) false
  have edges : 1100 ≤ GeneralAllowance.graphEdgeCount D :=
    Direct15.side_lower cap (show 85 ≤ 100 by decide) (by simp) (untrimmed good) false
  have sub : D ≤ F := fun _ _ e => e.1.elim (fun h => h.1) (fun h => h.1.1)
  have row (x : Fin 100) : (graphDegree D x : Int) ≤ 15 := by
    have le : graphDegree D x ≤ graphDegree F x := card_le_card fun y hy =>
      mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hy).2⟩
    have := graphDegree_le_of_cap free cap x
    omega
  have all := sum_le_sum (s := univ) (fun x _ => row x)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  change twice D ≤ (100 : Int)*15 at all
  rw [twice_eq_edges] at all
  omega

theorem safe_sixteen_of_100_le (lo : 100 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S, 16 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  have h := no_cap15_of_100_le lo h4
  rw [graphCap_iff_order67Cap] at h
  push Not at h
  obtain ⟨S,safe,large⟩ := h
  exact ⟨S,large,safe⟩

theorem transversal_sixteen_of_100_le (lo : 100 ≤ n) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 16 :=
  (Order67.exists_safe_iff_transversal_le h4 (by omega : 16 ≤ n)).mp
    (safe_sixteen_of_100_le lo h4)

theorem noObstruction_of_cap_le_fifteen (lo : 95 ≤ n) (cap : safeSetCap n ≤ 15) :
    NoObstruction n := by
  intro G h4 capped bad
  exact Direct15.exclude lo h4 (fun T h => (capped.2 T h).trans cap) bad

/-- No numerical value of H is assumed. -/
theorem safe_min_sixteen (lo : 95 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S, min 16 (H n) ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  by_cases cap : graphCap G 15
  · obtain ⟨S,size,safe⟩ := safe_of_colourable (colourable_of_cap15 lo h4 cap)
    exact ⟨S,by omega,safe⟩
  rw [graphCap_iff_order67Cap] at cap
  push Not at cap
  obtain ⟨S,safe,large⟩ := cap
  exact ⟨S,by omega,safe⟩

theorem transversal_min_sixteen (lo : 95 ≤ n) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min 16 (H n) :=
  (Order67.exists_safe_iff_transversal_le h4 (by omega : min 16 (H n) ≤ n)).mp
    (safe_min_sixteen lo h4)

theorem transversal_of_H_le_sixteen (lo : 95 ≤ n) (small : H n ≤ 16)
    (h4 : G.CliqueFree 4) : G.cliqueTransversalNumber ≤ n - H n := by
  simpa only [min_eq_right small] using transversal_min_sixteen lo h4

end Erdos151.GeneralLower.PaidDeletion
