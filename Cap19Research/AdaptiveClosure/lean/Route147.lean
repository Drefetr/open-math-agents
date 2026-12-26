import LoadLedger
import Order147
import Intrinsic20

/-! The route reduction at order 147 uses the new intrinsic order floor.
The regression lemmas also work at the old floor of nineteen. -/
namespace Erdos151.Cap19
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 147)} {F : Finset (Fin 147)} {k q : ℕ} {p a U : ℤ}

/-- The terminal payment, exact inactive bill and mean constraint all
apply to one terminal remainder. No Ramsey hypothesis is used. -/
theorem necessary_route147 (h4 : G.CliqueFree 4) (cap : graphCap G 19) :
    ∃ k F p a U, Ledger 19 20 16 G F k p a U ∧ Pool G F k U ∧
      20+k ≤ supportSize G ∧ 16+8*(k:ℤ) ≤ exc (J G) ∧
      payment 19 20 16 (supportSize G) k ≤ ((k:ℤ)+20)*p +
        2*(k+1:ℤ)*reserve 19 G univ + 38*exc (J G) ∧
      routeMean 19 20 16 (supportSize G) k ≤ ((k:ℤ)+20) *
        (3*(p+2*a)-4*U-32*((k:ℤ)+1)-4*bareLoss G F) +
        2*((k:ℤ)+1)*reserve 19 G univ := by
  have sz : OrderFloor G 20 := fun _ w => (intrinsic20 h4 w).1
  have fl : ∀ Q, Witness G Q → 16 ≤ exc Q := fun _ w => (intrinsic20 h4 w).2
  obtain ⟨k,F,p,a,w,g,r,size,en,price⟩ :=
    adaptive_walk_route (by decide) (by decide) (by decide) h4 cap sz fl (no_colourable147 cap)
  let U := ∑ x ∈ univ \ F, inactiveAt G x
  have l : Ledger 19 20 16 G F k p a U := ⟨w,g,r,rfl⟩
  refine ⟨k,F,p,a,U,l,l.pool,size,en,?_,l.mean (by decide) (by decide) h4 cap fl⟩
  norm_num at price
  exact price

/-- A single test for the five regressions with root maximum eleven. -/
theorem exclude_low_drop (h4 : G.CliqueFree 4) (cap : graphCap G 19)
    (l : Ledger 19 q 16 G F k p a U) (pos : 0 < k)
    (high : ∃ y ∈ liveSet G univ, adaptiveScore 19 G univ y ≤ -11)
    (low : graphWidth G - residual G F - 2*U < 16*((k:ℤ)+1)+22) : False := by
  obtain ⟨y,mem,hit⟩ := high
  have := l.first_excess h4 cap pos mem (m := 11) hit
  rw [l.width] at low
  omega

/-- A uniform linear upper envelope for the three loss charges at cap 19. -/
theorem zero_premium (h4 : G.CliqueFree 4) (cap : graphCap G 19) :
    lossPremium G univ 16 8 10 14 = 0 := by
  apply sum_eq_zero
  intro y hy
  have lim := (deficit_bounds h4 cap hy).2
  have low := into_nonneg (bare G) univ y
  unfold deficit at lim
  unfold supplement
  dsimp
  omega

def schedule70 (i : ℕ) : ℤ := if i < 9 then -1 else if i < 15 then -4 else -10

/-- The 70-row example only needs two energy sums and one cardinality.
The rest of its degree histogram and the terminal prices are immaterial. -/
theorem exclude70 (h4 : G.CliqueFree 4) (cap : graphCap G 19)
    (lo : 19 ≤ q) (hi : q ≤ 20)
    (l : Ledger 19 q 16 G F 23 p a U)
    (size : supportSize G ≤ 70) (energyBound : exc (J G) ≤ 270)
    (c1 : capacityPrice 19 G 0 (-2) 0 ≤ 132)
    (c2 : capacityPrice 19 G 0 (-5) 0 ≤ 87)
    (c3 : ((liveSet G univ).filter fun y => 0 ≤ liveCapacity 19 G (-11) y).card ≤ 13)
    (thin : graphWidth G - residual G F < 990) : False := by
  have sz : OrderFloor G q := fun _ w => hi.trans (intrinsic20 h4 w).1
  have fl : ∀ Q, Witness G Q → 16 ≤ exc Q := fun _ w => (intrinsic20 h4 w).2
  have scores : RouteScore 19 q 16 G F 23 schedule70 := by
    apply RouteForecast.score h4 cap (by decide) fl l.pool
      (RouteForecast.zero _ _ _ _ (by decide) h4 fl)
    · intro i j ij _
      unfold schedule70
      split_ifs <;> omega
    intro i lt
    refine Or.inr (Or.inl ?_)
    unfold CapacityCut schedule70
    split_ifs with h g
    · refine Or.inr ⟨0,le_rfl,?_⟩
      change capacityPrice 19 G i (-2) 0 < _
      rw [show capacityPrice 19 G i (-2) 0 = capacityPrice 19 G 0 (-2) 0 by
        simp only [capacityPrice, mul_zero]]
      omega
    · refine Or.inr ⟨0,le_rfl,?_⟩
      change capacityPrice 19 G i (-5) 0 < _
      rw [show capacityPrice 19 G i (-5) 0 = capacityPrice 19 G 0 (-5) 0 by
        simp only [capacityPrice, mul_zero]]
      omega
    · exact Or.inl (c3.trans_lt (by omega))
  have last : RouteLast 19 q 16 G F 0 := by
    intro P x _ hx _ en _
    have := live_weight_nonneg h4 (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)
    have := into_nonneg (bare G) P x
    unfold payAt
    omega
  have cover : JointCover G q 16 23 20 := by
    intro A B T _ room
    refine ⟨8,10,14,?_⟩
    rw [zero_premium h4 cap]
    have := Nat.mul_le_mul_right T (show 18 ≤ q-1 by omega)
    by_cases h : T = 0
    · have : A+B ≤ 2 := by omega
      omega
    · omega
  have sum : (∑ i ∈ range 23, schedule70 i) = -113 := by decide +kernel
  have paid := l.route.payment h4 sz fl scores last cover
  rw [sum] at paid
  rw [l.width] at thin
  have := (accounting l.walk).2.2.1
  omega

#print axioms necessary_route147
#print axioms exclude_low_drop
#print axioms zero_premium
#print axioms exclude70
end
end Erdos151.Cap19
