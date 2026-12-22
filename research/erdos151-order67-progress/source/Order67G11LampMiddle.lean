import Order67G11LampCases

namespace Erdos151.Order67.G11.Frontier.Transfer.Lamp
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

open TwentyFive

private theorem base21 (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (small : (live G univ).card = 21)
    (miss : Flow.afterLeaves X < 3*1278) :
    168 ≤ ∑ v ∈ live G univ, coldWeight (G.degree v) (bareDegree G v) := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  have each (x) (lx : x ∈ live G univ) : 8 ≤ coldWeight (G.degree x) (bareDegree G x) := by
    have done : live G (univ.erase x) = ∅ := by
      by_contra! ne
      have inc : live G (univ.erase x) ⊆ (live G univ).erase x := by
        intro y hy
        exact mem_erase.mpr ⟨(mem_erase.mp (live_subset _ _ hy)).1,live_mono G (erase_subset _ _) hy⟩
      have p := (live_minimum_eight ne).1.trans (card_le_card inc)
      rw [card_erase_of_mem lx,small] at p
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
    unfold Flow.afterLeaves at miss
    unfold R at paid
    have n := (live_degree lx).trans (insideMarked_mono G (subset_univ _) x)
    rw [insideMarked_univ] at n
    unfold coldWeight
    split <;> omega
  simpa only [sum_const,smul_eq_mul,small] using sum_le_sum each

private theorem dark_le (hd : ∀ v, G.degree v ≤ 13) :
    4*(dark G).card + (densePool G univ).card ≤ poolShortfall G := by
  have bill := sum_le_sum (s:=live G univ) (fun v _ => show
      4*(if bareDegree G v = 0 then 1 else 0) +
      (if 9 ≤ G.degree v - bareDegree G v then 1 else 0) ≤ 5 - bareDegree G v by
    have := hd v
    split_ifs <;> omega)
  rw [sum_add_distrib,←mul_sum,←card_filter] at bill
  rw [Flow.dense_sum]
  exact bill

set_option maxHeartbeats 1000000 in
theorem middle (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (ne : (live G univ).Nonempty) (small : (live G univ).card ≤ 41)
    (lo : 15 < poolExcess G) (hi : poolExcess G ≤ 27)
    (first : TwentyThree.Satisfied G X reqM0.row) :
    let T := poolEnergy G
    let E := poolExcess G
    let u := (densePool G univ).card
    let D := poolShortfall G
    let W := Flow.afterLeaves X
    let K := ∑ v ∈ live G univ, coldWeight (G.degree v) (bareDegree G v)
    3*131443 ≤ 100*W + 3*(33*T+152*E) ∨
    3*131604 ≤ 100*W + 3*(21*T+76*E+66*u+88*D) ∨
    3*132673 ≤ 100*W + 3*(57*T+12*E+80*u+110*D) ∨
    3*131423 ≤ 100*W + 3*(28*T+8*E+112*u+82*D+8*K) := by
  dsimp only
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have tn := (live_minimum_eight ne).1
  have ed := (pool_caps G hd ne).2.2.1
  have min := Flow.excess_cap hd
  have eq := pool_add G
  have den := live_dense_eight G univ
  have le := excess_le_pool G
  simp only [TwentyThree.Satisfied, Requirement.row, TwentyThree.Requirement.evaluate, reqM0] at first
  obtain ⟨a,b,c⟩ := cases h4 cap X small hi
  by_cases done : 3*1278 ≤ Flow.afterLeaves X
  · left; omega
  by_cases cool : ((live G univ).card ≤ 31 ∧ poolExcess G ≤ 21 ∨ poolExcess G ≤ 19)
  · have p := (a cool).resolve_left done
    right; right; right
    by_cases short : (live G univ).card = 21
    · have := base21 h4 cap X short (by omega)
      omega
    omega
  by_cases early : (live G univ).card ≤ 30
  · rcases b early with h|h
    · left; omega
    have := dark_le hd
    right; left; omega
  have line := (Fork.five_live hd).2
  have bound : (densePool G univ).card ≤ poolExcess G := by
    rw [Flow.dense_sum]
    unfold poolExcess
    exact sum_le_sum (fun _ _ => by split <;> omega)
  rcases c (by omega) with m|m|m
  · have a : 19+poolExcess G ≤ (densePool G univ).card+poolShortfall G := by omega
    have b : 151+7*poolExcess G ≤ 8*(densePool G univ).card+7*poolShortfall G := by omega
    right; right; left; omega
  · right; right; left; omega
  · left; omega

#print axioms middle
end Erdos151.Order67.G11.Frontier.Transfer.Lamp