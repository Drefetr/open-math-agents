import Order67ThirteenHighTwelveSelectedEightFourPrivate
import Order67ThirteenHighTwelvePrivateCapacitySplit
import Order67ThirteenHighTwelveMixedRegularGradeFloor
import Order67ThirteenHighTwelveCycleTenActualHighSupportUnique
import Order67ThirteenHighTwelveThreeMarksMixedPrivateLows

/-! One grade-eight unmarked high cannot lie on a ten-cycle through all ten unmarked highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem rank_twelve_original_cycle_ten_not_single_eight {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun j => 6 ≤ bareDegree G j
    let M := H.filter fun j => spokes G H j = 8
    M.card = 3 → (∀ j ∈ H, spokes G H j ≠ 8 → bareContacts G H j = 2) →
    ∀ f : Fin 10 ↪ Fin 67, univ.image f = H \ M →
    (∀ i j, cycle10Adj i j → G.Adj (f i) (f j)) →
    ∀ z ∈ H \ M, bareDegree G z = 8 → (∀ y ∈ H \ M, y ≠ z → bareDegree G y = 9) → False := by
  intro H M hm hTwo f hImage hCycle z hz hb8 hRest
  have hH : H.card = 13 := hc
  have hzH := (mem_sdiff.mp hz).1
  have hzOff : spokes G H z ≠ 8 := fun h8 => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hzH,h8⟩)
  have h := original_graph_after_isolation hG hc hn ha (show 1 ≤ M.card by omega)
  have hLow (y : Fin 67) (hy : y ∉ H) : bareDegree G y ≤ 5 := by
    by_contra! hb
    exact hy (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have hCap (y : Fin 67) (hy : y ∈ H) : bareDegree G y ≤ 9 :=
    (rank_twelve_original_two_regular_grades_eight_nine hG hc hn ha hm hTwo).1 y hy |>.2
  have hSeven (y : Fin 67) (hy : y ∈ H) (hb : bareDegree G y = 9) : spokes G H y = 7 := by
    have hoff : spokes G H y ≠ 8 := fun h8 => by have := marked_grade h y hy h8; omega
    have h2 := hTwo y hy hoff
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    omega
  have hz2 := hTwo z hzH hzOff
  have hz6 : spokes G H z = 6 := by
    have := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    omega
  obtain ⟨x,hxB⟩ := card_pos.mp (show 0 < (H.filter (Bare G z)).card from by
    change 0 < bareContacts G H z
    omega)
  obtain ⟨hxH,hzx⟩ := mem_filter.mp hxB
  have hxU : x ∈ H \ M := mem_sdiff.mpr ⟨hxH,fun hxM =>
    (h.1 x hxH (mem_filter.mp hxM).2).1 z hzH hzx.1.symm⟩
  have hx9 := hRest x hxU hzx.1.ne.symm
  have hx7 := hSeven x hxH hx9
  obtain ⟨e,hOut,heN,heW,heK,heR,_,_,_,_⟩ :=
    three_marks_two_regular_nine_seven_root_incidence ctx hH ha h hm hCap hTwo hxH hx9 hx7
  let S := e.J ∩ H
  have hSc : S.card = 8 := heW
  have hMarks (y : Fin 67) (t : Endpoint G H (bareRow G y)) (hk : t.markCount = 3) :
      M ⊆ t.J ∩ H := by
    have hs : t.J ∩ M = M := eq_of_subset_of_card_le inter_subset_right (by
      change M.card ≤ t.markCount
      omega)
    intro j hj
    exact mem_inter.mpr ⟨(mem_inter.mp (hs.symm ▸ hj)).1,(mem_filter.mp hj).1⟩
  have hMS : M ⊆ S := hMarks x e heK
  have hzS : z ∈ S := by
    have hA := (ManyHigh.bare_row_cut (G := G) (H := H) x).2.trans (hTwo x hxH (by omega))
    have hs := e.bare_row_bounds.1
    have hg := e.high_growth
    have hKeep : bareRow G x ∩ H ⊆ e.J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    exact mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,flipBare hzx⟩,hzH⟩),hzH⟩
  have hLoss := (six_spoke_in_twelve_support_forces_four_private ctx hH e heN heW heK hxH heR hzS hz6).1
  let O := H \ S
  let N := (S \ M).erase z
  have hSH : S ⊆ H := inter_subset_right
  have hIn : H ⊆ M ∪ univ.image f := by
    rw [hImage]
    intro j hj
    by_cases hmj : j ∈ M
    · exact mem_union_left _ hmj
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hj,hmj⟩)
  have hDis : Disjoint M (univ.image f) := by rw [hImage]; exact disjoint_sdiff
  have hOut4 (y : Fin 67) (hy : y ∈ O) : 4 ≤ (highBarePrivateFiber G H y).card := by
    obtain ⟨hyH,hyS⟩ := mem_sdiff.mp hy
    have hyU : y ∈ H \ M := mem_sdiff.mpr ⟨hyH,fun hyM => hyS (hMS hyM)⟩
    have hy9 := hRest y hyU (fun he => hyS (he ▸ hzS))
    obtain ⟨t,htOut,htN,htW,htK,htR,_,_,_,_⟩ :=
      three_marks_two_regular_nine_seven_root_incidence ctx hH ha h hm hCap hTwo hyH hy9 (hSeven y hyH hy9)
    have heq := cycle_ten_actual_high_support_missing_vertex_unique G f f.injective hCycle M S (t.J ∩ H)
      hm hDis hMS (hMarks y t htK) (hSH.trans hIn) (inter_subset_right.trans hIn) heW htW
      (e.independent.mono (by intro j hj; exact (mem_inter.mp hj).1))
      (t.independent.mono (by intro j hj; exact (mem_inter.mp hj).1))
      y (hImage ▸ hyU) hyS (fun hj => htOut (mem_inter.mp hj).1)
    exact (six_spoke_in_twelve_support_forces_four_private ctx hH t htN htW htK hyH htR (heq ▸ hzS) hz6).2
  have hNsub : N ⊆ S := (erase_subset _ _).trans sdiff_subset
  have hIn3 (y : Fin 67) (hy : y ∈ N) : 3 ≤ (highBarePrivateFiber G H y).card := by
    have hyH := hSH (hNsub hy)
    have hy9 := hRest y (mem_sdiff.mpr ⟨hyH,(mem_sdiff.mp (mem_of_mem_erase hy)).2⟩) (mem_erase.mp hy).1
    exact mixed_two_regular_root_three_private_lows ctx hH ha h hm hCap hTwo hyH hy9 (hSeven y hyH hy9)
  have hzSM := mem_sdiff.mpr ⟨hzS,(mem_sdiff.mp hz).2⟩
  have hNc : N.card = 4 := by rw [show N = (S \ M).erase z from rfl,card_erase_of_mem hzSM,card_sdiff_of_subset hMS,hSc,hm]
  have hOc : O.card = 5 := by rw [show O = H \ S from rfl,card_sdiff_of_subset hSH,hH,hSc]
  have hSPO (j : Fin 67) (hj : j ∈ S) :
      7+(if j ∈ M then 1 else 0) ≤ spokes G H j + (if j = z then 1 else 0) := by
    by_cases hjz : j = z
    · subst j
      simp [hz6,(mem_sdiff.mp hz).2]
    by_cases hjM : j ∈ M
    · simp [hjM,hjz,(mem_filter.mp hjM).2]
    · have hjH := hSH hj
      have h7 := hSeven j hjH (hRest j (mem_sdiff.mpr ⟨hjH,hjM⟩) hjz)
      simp [hjM,hjz,h7]
  have hPay := sum_le_sum hSPO
  have hsM : S.filter (fun j => j ∈ M) = M := by
    ext j; simp only [mem_filter]; exact ⟨And.right,fun hj => ⟨hMS hj,hj⟩⟩
  have hsz : S.filter (fun j => j = z) = {z} := by ext j; simp +contextual [hzS]
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,hsM,hsz] at hPay
  simp only [sum_const,smul_eq_mul,mul_one,card_singleton] at hPay
  have hOutTotal := sum_le_sum hOut4
  have hInTotal := sum_le_sum hIn3
  simp only [sum_const,smul_eq_mul,hOc,hNc] at hOutTotal hInTotal
  have hOsub : O ⊆ H \ e.J := fun j hj => mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun hjJ =>
    (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨hjJ,(mem_sdiff.mp hj).1⟩)⟩
  have bound := selected_spokes_private_capacity e hNsub hOsub
  change (∑ j ∈ S, spokes G H j) + _ + _ ≤ _ at bound
  have hLow54 : (lows H).card = 54 := by simp [lows,card_sdiff_of_subset (subset_univ H),hH]
  omega

#print axioms rank_twelve_original_cycle_ten_not_single_eight
end Erdos151.Order67.AfterIsolation
