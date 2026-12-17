import Order67G11LampDrop
import Order67G11ForkDouble

namespace Erdos151.Order67.G11.Frontier.Transfer.Lamp
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}


def coldWeight (d b : Nat) : Nat := if b ≤ 3 then min (d-b) (14-2*b) else 0

theorem short_drop (c q e E : Nat) (l : 2 ≤ c) (h : c ≤ 10)
    (drop : e + (if 21 ≤ c then 8 else max (8+q) (8*c+2*q-2*(c*c/3))) ≤ E) :
    e+14 ≤ E := by
  rw [if_neg (show ¬21 ≤ c by omega)] at drop
  interval_cases c <;> omega

theorem cold (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (small : ((live G univ).card ≤ 31 ∧ poolExcess G ≤ 21) ∨
      ((live G univ).card ≤ 41 ∧ poolExcess G ≤ 19)) :
    3*1278 ≤ Flow.afterLeaves X ∨
      8*((live G univ).card - (densePool G univ).card) ≤
        ∑ v ∈ live G univ, coldWeight (G.degree v) (bareDegree G v) := by
  by_cases good : 3*1278 ≤ Flow.afterLeaves X
  · exact .inl good
  right
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  have each (x) (lx : x ∈ live G univ) :
      insideMarked G (lightPool G univ) x ≤ coldWeight (G.degree x) (bareDegree G x) := by
    by_cases off : 1 ≤ insideMarked G (lightPool G univ) x
    case neg => omega
    have loss := offers_loss (show x ∈ offers G univ 1 from mem_filter.mpr ⟨lx,off⟩)
    have done : live G (univ.erase x) = ∅ := by
      by_contra! alive
      let c := (live G univ \ live G (univ.erase x)).card
      obtain ⟨size,lo⟩ := live_minimum_eight alive
      have eq : c = (live G univ).card - (live G (univ.erase x)).card :=
        card_sdiff_of_subset (live_mono G (erase_subset x univ))
      change 2 ≤ c at loss
      have upper : c < 21 := by omega
      have pool := excess_le_pool G
      by_cases big : 11 ≤ c
      · have drop := large_drop (G:=G) (univ.erase x) big upper
        omega
      have drop := short_drop c _ _ _ loss (by omega) (live_drop_eight h4 lx)
      omega
    let R := (univ : Finset (Fin 67)).erase x
    have keep : highSet G ⊆ R := Surge.high_kept hd (subset_univ _) lx
    have sub : quiet G ⊆ R := Surge.quiet_kept (subset_univ _) lx
    have price := Tide.price_step lx (subset_univ _)
    have init := leafWidth_univ G X
    rw [show residualBare G univ x = bareDegree G x from rfl] at price
    have count : Rᶜ.card = 1 := by simp [R]
    obtain ⟨e,fit,paid⟩ := Pair.leaf_fits G R keep (Surge.bare_bound hd) sub cap
      (good_of_live_empty h4 done)
    have lo : 312 ≤ e := Surge.minimum count (by decide) (by decide) fit
    unfold Flow.afterLeaves at good
    unfold R at paid
    have m := insideMarked_mono G (show lightPool G univ ⊆ live G univ from filter_subset _ _) x
    have n := insideMarked_mono G (show lightPool G univ ⊆ univ from subset_univ _) x
    rw [insideMarked_univ] at n
    have high := hd x
    unfold coldWeight
    split <;> omega
  have left (x) (h : x ∈ lightPool G univ) : 8 ≤ insideMarked G (live G univ) x :=
    live_degree (mem_filter.mp h).1
  have total := (sum_le_sum left).trans ((insideMarked_cross G _ _).trans_le (sum_le_sum each))
  rw [sum_const,smul_eq_mul] at total
  have := card_sdiff_add_card_eq_card (show lightPool G univ ⊆ live G univ from filter_subset _ _)
  unfold densePool
  omega

#print axioms cold
end Erdos151.Order67.G11.Frontier.Transfer.Lamp