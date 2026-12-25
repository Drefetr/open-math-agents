import GeneralCap14Scalar

/-!
The two cuts control the initial live energy and give upper prices for
width plus twice the literal cap-14 debt. No classification of the
possible high counts or retained-link hypotheses is required.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y : Fin n}

theorem support_witness (w : Witness G Q) : order Q ≤ supportSize G := by
  unfold order supportSize gcount graphSupport
  apply card_le_card
  intro v hv
  simp only [mem_filter,mem_univ,true_and] at hv ⊢
  exact ⟨Q,w,hv⟩

/-- Even the weakest critical-witness inputs leave at most five
deletions. The bound holds before any choice of the walk. -/
theorem energy_upper (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) : exc (J G) < 48 := by
  obtain ⟨q,e⟩ := intrinsic_floors h4 w
  have size := q.trans (support_witness w)
  have est := energyPrice.bound energyPrice_checked h4 cap w size
  dsimp only [energyPrice] at est
  have credit := mul_le_mul_of_nonneg_left (show (21 : Int) ≤ supportSize G by omega)
    (show (0:Int) ≤ n-85 by omega)
  linarith only [credit,show (85:Int) ≤ n by omega,e,est]

/-- The same contact estimates alone exclude a witness above order 89. -/
theorem order_upper (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) : n ≤ 89 := by
  by_contra! large
  obtain ⟨q,e⟩ := intrinsic_floors h4 w
  have size := q.trans (support_witness w)
  have energy := energy_witness h4 w
  have est := orderPrice.bound orderPrice_checked h4 cap w size
  dsimp only [orderPrice] at est
  have credit := mul_le_mul_of_nonneg_left (show (21 : Int) ≤ supportSize G by omega)
    (show (0:Int) ≤ n-90 by omega)
  linarith only [credit,show (21:Int) ≤ supportSize G by omega,
    show (90:Int) ≤ n by omega,e,est,energy]

/-- The upper estimate applies to any candidate length obeying the
actual support and energy bounds. -/
theorem width_upper (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) {k : Nat} (size : 21+k ≤ supportSize G)
    (energy : 8*((k : Int)+1) ≤ exc (J G)) :
    graphWidth G + 2*D14 G + 20*k < 2184 + 36*((n : Int)-85) := by
  have e := (intrinsic_floors h4 w).2
  have high := energy_upper lo h4 cap w
  have credit : 0 ≤ 4*((n : Int)-85)*supportSize G :=
    mul_nonneg (by omega) (by omega)
  by_cases large : 28 ≤ supportSize G
  · have est := width28.bound width28_checked h4 cap w large
    dsimp only [width28] at est
    omega
  by_cases mid : 26 ≤ supportSize G
  · have est := width26.bound width26_checked h4 cap w mid
    dsimp only [width26] at est
    omega
  by_cases a : 25 ≤ supportSize G
  · have est := width25.bound width25_checked h4 cap w a
    dsimp only [width25] at est
    omega
  by_cases b : 24 ≤ supportSize G
  · have est := width24.bound width24_checked h4 cap w b
    dsimp only [width24] at est
    omega
  by_cases c : 23 ≤ supportSize G
  · have est := width23.bound width23_checked h4 cap w c
    dsimp only [width23] at est
    omega
  by_cases d : 22 ≤ supportSize G
  · have est := width22.bound width22_checked h4 cap w d
    dsimp only [width22] at est
    omega
  have est := width21.bound width21_checked h4 cap w (show 21 ≤ supportSize G by omega)
  dsimp only [width21] at est
  omega

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
