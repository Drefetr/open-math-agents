import Order67ThirteenHighTenSelectedMateSuccessorThreeHighEightCrossingRound4
/-! Four selected columns plus two retained high vertices cannot overcharge three highs. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_raw_seventy_two_full_column_insertion_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {J S R : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    {y v z : Fin 67} (hyJ : y ∉ J) (hyKeep : 8 ≤ bareContacts G J y)
    (hRawCap : (∑ a ∈ J, bareDegree G a) ≤ 70)
    (hS3 : S.card = 3) (hSout : S ⊆ univ \ J) (hyS : y ∉ S)
    (hR4 : R.card = 4) (hRsub : R ⊆ J)
    (hvJ : v ∈ J) (hzJ : z ∈ J) (hvz : v ≠ z) (hvR : v ∉ R) (hzR : z ∉ R)
    (hRcross : ∀ r ∈ R, 1 ≤ bareContacts G S r)
    (hVcross : 2 ≤ bareContacts G S v) (hZcross : 2 ≤ bareContacts G S z) : False := by
  let M := insert v (insert z R)
  have hMsub : M ⊆ J := insert_subset hvJ (insert_subset hzJ hRsub)
  have hRsum : 4 ≤ ∑ r ∈ R, bareContacts G S r := by
    have hh := sum_le_sum (s := R) (f := fun _ => (1 : ℕ)) hRcross
    simpa [hR4] using hh
  have hvNot : v ∉ insert z R := by simp [hvz,hvR]
  have hCross : 8 ≤ ∑ r ∈ M, bareContacts G S r := by
    change 8 ≤ ∑ r ∈ insert v (insert z R), bareContacts G S r
    rw [sum_insert hvNot,sum_insert hzR]
    omega
  exact thirteen_ten_raw_seventy_three_high_eight_crossings_impossible_round4
    hG hNo14 hAlpha hJ hJ10 hyJ hyKeep hRawCap hS3 hSout hyS hMsub hCross

#print axioms thirteen_ten_raw_seventy_two_full_column_insertion_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
