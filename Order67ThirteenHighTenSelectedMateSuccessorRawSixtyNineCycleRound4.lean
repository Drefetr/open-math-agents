import Order67ThirteenHighTenSelectedMateSuccessorRawSixtyNineRound4
/-! A three-contact cycle partner forbids any raw-69 retained-root successor. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_raw_sixty_nine_cycle_root_retention_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    {y t v r₁ r₂ : Fin 67} (hyJ : y ∉ J) (hyKeep : 8 ≤ bareContacts G J y)
    (hRawCap : (∑ a ∈ J, bareDegree G a) ≤ 69)
    (hty : t ≠ y) (hvJ : v ∈ J) (hr₁J : r₁ ∈ J) (hr₂J : r₂ ∈ J)
    (hvr₁ : v ≠ r₁) (hvr₂ : v ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (htv : Bare G t v) (ht₁ : Bare G t r₁) (ht₂ : Bare G t r₂) : False := by
  have htJ : t ∉ J := by
    intro htJ
    exact hJ htJ hvJ htv.1.ne htv.1
  have hThree : ({v,r₁,r₂} : Finset (Fin 67)).card = 3 := by
    simp [hvr₁,hvr₂,hr₁r₂]
  have hSub : ({v,r₁,r₂} : Finset (Fin 67)) ⊆ J.filter (Bare G t) := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hvJ,htv⟩
    · exact mem_filter.mpr ⟨hr₁J,ht₁⟩
    · exact mem_filter.mpr ⟨hr₂J,ht₂⟩
  have hContacts : 3 ≤ bareContacts G J t := by
    have hh := card_le_card hSub
    change ({v,r₁,r₂} : Finset (Fin 67)).card ≤ bareContacts G J t at hh
    omega
  have hh := thirteen_ten_raw_sixty_nine_zero_other_excess_round4
    hG hNo14 hAlpha hJ hJ10 hyJ hyKeep hRawCap t htJ hty
  omega

#print axioms thirteen_ten_raw_sixty_nine_cycle_root_retention_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
