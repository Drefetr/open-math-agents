import Order67ThirteenHighTenSelectedMateSuccessorTwoHighCrossingRound4
/-! Four retained columns and a full column overcharge two outside highs. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_raw_seventy_four_plus_two_crossings_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {J S R : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    {y q : Fin 67} (hyJ : y ∉ J) (hyKeep : 8 ≤ bareContacts G J y)
    (hRawCap : (∑ a ∈ J, bareDegree G a) ≤ 70)
    (hS2 : S.card = 2) (hSout : S ⊆ univ \ J) (hyS : y ∉ S)
    (hR4 : R.card = 4) (hRsub : R ⊆ J) (hqJ : q ∈ J) (hqR : q ∉ R)
    (hRcross : ∀ r ∈ R, 1 ≤ bareContacts G S r)
    (hQcross : 2 ≤ bareContacts G S q) : False := by
  let M := insert q R
  have hMsub : M ⊆ J := insert_subset hqJ hRsub
  have hRsum : 4 ≤ ∑ r ∈ R, bareContacts G S r := by
    have hh := sum_le_sum (s := R) (f := fun _ => (1 : ℕ)) hRcross
    simpa [hR4] using hh
  have hCross : 6 ≤ ∑ r ∈ M, bareContacts G S r := by
    change 6 ≤ ∑ r ∈ insert q R, bareContacts G S r
    rw [sum_insert hqR]
    omega
  exact thirteen_ten_raw_seventy_two_high_six_crossings_impossible_round4
    hG hNo14 hAlpha hJ hJ10 hyJ hyKeep hRawCap hS2 hSout hyS hMsub hCross

#print axioms thirteen_ten_raw_seventy_four_plus_two_crossings_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
