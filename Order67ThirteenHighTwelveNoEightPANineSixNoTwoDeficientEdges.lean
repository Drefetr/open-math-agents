import Order67ThirteenHighTwelveNoEightPAEightSixNoDeficientEdge

/-! A (9,6) high has at most one non-P deficient bare high neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_p_a_nine_six_no_two_other_deficient_neighbors
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a q r s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) (hap : Bare G a p)
    (hqH : q ∈ H) (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 6)
    (hrH : r ∈ H) (hr6 : spokes G H r ≤ 6) (hrp : r ≠ p)
    (hsH : s ∈ H) (hs6 : spokes G H s ≤ 6) (hsp : s ≠ p) (hrs : r ≠ s)
    (hqr : Bare G q r) (hqs : Bare G q s) : False := by
  have hqNotp : q ≠ p := by intro he; subst q; omega
  have hqa : q ≠ a := by intro he; subst q; omega
  have hp5 := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hpH hp10
  have hqCut := (bare_row_cut (G := G) (H := H) q).1
  have hqContacts : bareContacts G H q = (bareRow G q ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext w; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
  have hqThree : bareContacts G H q = 3 := by omega
  obtain ⟨J,hJ,hLocal,hJ11,hWidth,hKeep,hRet,hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH ha9 ha7
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hap⟩,hpH⟩)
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
  have hsJ := hForbid s hsH hsp hs6
  have hShort := rank_twelve_no_eight_p_a_terminal_zero_shortage c hH hAlpha hSpokes
    hpH hp10 haH ha9 ha7 hap hJ hLocal hJ11 hWidth hKeep hRet
  have hSelectedTwo := hShort.2 q (mem_sdiff.mpr ⟨hqH,hqJ⟩) hqa
  let E := (J ∩ H).filter (Bare G q)
  let F := H.filter (Bare G q)
  have hE2 : 2 ≤ E.card := hSelectedTwo
  have hF3 : F.card = 3 := hqThree
  have hrNot : r ∉ E := by intro he; exact hrJ (mem_inter.mp (mem_filter.mp he).1).1
  have hsNot : s ∉ E := by intro he; exact hsJ (mem_inter.mp (mem_filter.mp he).1).1
  have hrNot' : r ∉ insert s E := by simp [hrs, hrNot]
  have hSub : insert r (insert s E) ⊆ F := by
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | rfl | hzE
    . exact mem_filter.mpr ⟨hrH,hqr⟩
    . exact mem_filter.mpr ⟨hsH,hqs⟩
    . exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hzE).1).2,(mem_filter.mp hzE).2⟩
  have hc := card_le_card hSub
  rw [card_insert_of_notMem hrNot', card_insert_of_notMem hsNot] at hc
  omega

#print axioms rank_twelve_no_eight_p_a_nine_six_no_two_other_deficient_neighbors
end Erdos151.Order67
