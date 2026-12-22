import Order67ThirteenHighTwelveNoEightNineAExteriorLeafPATerminal
import Order67ThirteenHighTwelveNoEightNineASevenExteriorSixProfiles

/-! An (8,6) high has no deficient high bare neighbor other than P. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_nine_a_leaf_eight_six_no_other_deficient_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a x q r : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) (hap : Bare G a p)
    (hxH : x ∈ H) (hx7 : spokes G H x = 7)
    (hxA : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hqH : q ∈ H) (hq8 : bareDegree G q = 8) (hq6 : spokes G H q = 6)
    (hrH : r ∈ H) (hr6 : spokes G H r ≤ 6) (hrp : r ≠ p) : ¬ Bare G q r := by
  intro hqr
  have hqNotp : q ≠ p := by intro he; subst q; omega
  have hqNotx : q ≠ x := by intro he; subst q; omega
  have hqa : q ≠ a := by intro he; subst q; omega
  have hp5 := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hpH hp10
  have hqProfile := rank_twelve_no_eight_nine_a_seven_exterior_six_spoke_profiles c hH hAlpha hSpokes hA9
    hpH hp10 hxH hx7 hxA hqH hqNotx hqNotp hq6
  have hqTwo : bareContacts G H q = 2 := by rcases hqProfile with h | h <;> omega
  obtain ⟨J,hJ,hLocal,hJ11,hWidth,hKeep,hRet,hTotal,hpJ,hxJ,hExact⟩ :=
    rank_twelve_no_eight_nine_a_exterior_leaf_p_a_terminal c hH hAlpha hSpokes hA9
      hpH hp10 haH ha9 ha7 hap hxH hx7 hxA
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes haH hJ hJ11 hRet
  have hForbid (z : Fin 67) (hzH : z ∈ H) (hzp : z ≠ p) (hz6 : spokes G H z ≤ 6) : z ∉ J := by
    intro hzJ
    have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,z} : Finset (Fin 67))) (t := J ∩ H)
      (f := fun t => 7 - spokes G H t)
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
          . exact mem_inter.mpr ⟨hpJ,hpH⟩
          . exact mem_inter.mpr ⟨hzJ,hzH⟩)
      (by intros; omega)
    simp [Ne.symm hzp] at hPair
    omega
  have hqJ := hForbid q hqH hqNotp (by omega)
  have hrJ := hForbid r hrH hrp hr6
  have hSelectedTwo := (hExact q (mem_sdiff.mpr ⟨hqH,hqJ⟩) hqa).1
  let E := (J ∩ H).filter (Bare G q)
  let F := H.filter (Bare G q)
  have hEsub : E ⊆ F := filter_subset_filter _ inter_subset_right
  have hE2 : E.card = 2 := by change bareContacts G (J ∩ H) q = 2; exact hSelectedTwo
  have hF2 : F.card = 2 := hqTwo
  have heq : E = F := eq_of_subset_of_card_le hEsub (by omega)
  have hrF : r ∈ F := mem_filter.mpr ⟨hrH,hqr⟩
  have hrE : r ∈ E := heq.symm ▸ hrF
  exact hrJ (mem_inter.mp (mem_filter.mp hrE).1).1

#print axioms rank_twelve_no_eight_nine_a_leaf_eight_six_no_other_deficient_neighbor
end Erdos151.Order67
