import Order67ThirteenHighTenSelectedMateSuccessorExcessRound4
/-! A raw-69 ten-set retaining eight root contacts has no other excess. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_raw_sixty_nine_zero_other_excess_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    {y : Fin 67} (hyJ : y ∉ J) (hyKeep : 8 ≤ bareContacts G J y)
    (hRawCap : (∑ a ∈ J, bareDegree G a) ≤ 69) :
    ∀ p, p ∉ J → p ≠ y → bareContacts G J p ≤ 2 := by
  have hRaw70 : (∑ a ∈ J, bareDegree G a) ≤ 70 := by omega
  obtain ⟨hEach,_,hExact⟩ := thirteen_ten_raw_seventy_one_other_excess_round4
    hG hNo14 hAlpha hJ hJ10 hyJ hyKeep hRaw70
  intro p hpJ hpy
  by_contra hn
  have hp3 : 3 ≤ bareContacts G J p := by omega
  have hh := (hExact p hpJ hpy hp3).1
  omega

#print axioms thirteen_ten_raw_sixty_nine_zero_other_excess_round4
end
end Erdos151.Order67.ElevenHighThirteen
