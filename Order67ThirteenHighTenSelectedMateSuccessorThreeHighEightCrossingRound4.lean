import Order67ThirteenHighTenSelectedMateSuccessorExcessRound4
/-! Three outside highs cannot receive eight crossings into a raw-seventy successor. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_raw_seventy_three_high_eight_crossings_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {J S M : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    {y : Fin 67} (hyJ : y ∉ J) (hyKeep : 8 ≤ bareContacts G J y)
    (hRawCap : (∑ a ∈ J, bareDegree G a) ≤ 70)
    (hS3 : S.card = 3) (hSout : S ⊆ univ \ J) (hyS : y ∉ S)
    (hMsub : M ⊆ J) (hCross : 8 ≤ ∑ x ∈ M, bareContacts G S x) : False := by
  obtain ⟨hEach,hUnique,_⟩ := thirteen_ten_raw_seventy_one_other_excess_round4
    hG hNo14 hAlpha hJ hJ10 hyJ hyKeep hRawCap
  have hSub (p : Fin 67) : bareContacts G M p ≤ bareContacts G J p := by
    have h : M.filter (Bare G p) ⊆ J.filter (Bare G p) := by
      intro q hq
      exact mem_filter.mpr ⟨hMsub (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
    exact card_le_card h
  have hBound := sum_le_sum (s := S) (fun p _ => hSub p)
  have hComm := sum_bareContacts_comm (G := G) M S
  have hLower : 8 ≤ ∑ p ∈ S, bareContacts G J p := by omega
  have hEach3 (p : Fin 67) (hp : p ∈ S) : bareContacts G J p ≤ 3 := by
    have hpJ : p ∉ J := (mem_sdiff.mp (hSout hp)).2
    have hpy : p ≠ y := fun he => hyS (he ▸ hp)
    exact hEach p hpJ hpy
  have hExist : ∃ p ∈ S, 3 ≤ bareContacts G J p := by
    by_contra hn
    have hEach2 (p : Fin 67) (hp : p ∈ S) : bareContacts G J p ≤ 2 := by
      by_contra hh
      exact hn ⟨p,hp,by omega⟩
    have hh := sum_le_sum (s := S) (g := fun _ => (2 : ℕ)) hEach2
    simp [hS3] at hh
    omega
  obtain ⟨p,hp,hp3⟩ := hExist
  have hpJ : p ∉ J := (mem_sdiff.mp (hSout hp)).2
  have hpy : p ≠ y := fun he => hyS (he ▸ hp)
  have hRest2 (q : Fin 67) (hq : q ∈ S.erase p) : bareContacts G J q ≤ 2 := by
    have hqS := mem_of_mem_erase hq
    have hqJ : q ∉ J := (mem_sdiff.mp (hSout hqS)).2
    have hqy : q ≠ y := fun he => hyS (he ▸ hqS)
    have hqp : q ≠ p := (mem_erase.mp hq).1
    exact hUnique p q hpJ hqJ hpy hqy hqp.symm hp3
  have hRestCard : (S.erase p).card = 2 := by rw [card_erase_of_mem hp,hS3]
  have hRestSum := sum_le_sum (s := S.erase p) (g := fun _ => (2 : ℕ)) hRest2
  simp [hRestCard] at hRestSum
  have hErase := sum_erase_add (s := S) (f := fun p => bareContacts G J p) hp
  have hpCap := hEach3 p hp
  omega

#print axioms thirteen_ten_raw_seventy_three_high_eight_crossings_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
