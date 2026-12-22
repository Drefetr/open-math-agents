import Order67ThirteenHighTenSelectedMateSuccessorExcessRound4
/-! Three outside highs cannot contribute nine incidences to a raw-seventy successor. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_raw_seventy_three_high_nine_crossings_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {J S M : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    {y : Fin 67} (hyJ : y ∉ J) (hyKeep : 8 ≤ bareContacts G J y)
    (hRawCap : (∑ a ∈ J, bareDegree G a) ≤ 70)
    (hS3 : S.card = 3) (hSout : S ⊆ univ \ J) (hyS : y ∉ S)
    (hMsub : M ⊆ J) (hCross : 9 ≤ ∑ x ∈ M, bareContacts G S x) : False := by
  obtain ⟨hEach,hUnique,_⟩ := thirteen_ten_raw_seventy_one_other_excess_round4
    hG hNo14 hAlpha hJ hJ10 hyJ hyKeep hRawCap
  have hSub (p : Fin 67) : bareContacts G M p ≤ bareContacts G J p := by
    have h : M.filter (Bare G p) ⊆ J.filter (Bare G p) := by
      intro q hq
      exact mem_filter.mpr ⟨hMsub (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
    exact card_le_card h
  have hBound := sum_le_sum (s := S) (fun p _ => hSub p)
  have hComm := sum_bareContacts_comm (G := G) M S
  have hLower : 9 ≤ ∑ p ∈ S, bareContacts G J p := by omega
  have hEach3 (p : Fin 67) (hp : p ∈ S) : bareContacts G J p ≤ 3 := by
    have hpJ : p ∉ J := (mem_sdiff.mp (hSout hp)).2
    have hpy : p ≠ y := fun he => hyS (he ▸ hp)
    exact hEach p hpJ hpy
  have hUpper := sum_le_sum (s := S) (g := fun _ => (3 : ℕ)) hEach3
  have hAllEq : (∑ p ∈ S, bareContacts G J p) = ∑ _p ∈ S, (3 : ℕ) := by
    simp [hS3] at hUpper ⊢
    omega
  have hAll := (sum_eq_sum_iff_of_le hEach3).mp hAllEq
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have hpJ : p ∉ J := (mem_sdiff.mp (hSout hp)).2
  have hqJ : q ∉ J := (mem_sdiff.mp (hSout hq)).2
  have hpy : p ≠ y := fun he => hyS (he ▸ hp)
  have hqy : q ≠ y := fun he => hyS (he ▸ hq)
  have hp3 := hAll p hp
  have hq3 := hAll q hq
  have hh := hUnique p q hpJ hqJ hpy hqy hpq (by omega)
  omega

#print axioms thirteen_ten_raw_seventy_three_high_nine_crossings_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
