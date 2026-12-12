import Order67ThirteenHighTwelveNoPSixOneIsolateRaw89TerminalGradesRound4

/-! A raw-89 one-isolate terminal has an off-hub high column of excess. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_one_isolate_raw89_high_excess_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hIso : (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 1)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (huv : Bare G u v)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hvJ : v ∈ J) (hWidth : (J ∩ H).card = 7) (hR : bareContacts G (J \ H) u = 5)
    (hK5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hD : (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card)
    (hRaw89 : (∑ x ∈ J, bareDegree G x) = 89) :
    ∃ z ∈ (H \ J).erase u, 3 ≤ bareContacts G J z := by
  let U := H.filter fun y => spokes G H y = 8
  let M := U.filter (fun z => bareContacts G H z = 0)
  let T := J ∩ U
  let S := J ∩ H
  let Q := S \ T
  let R := T \ M
  let O := H \ J
  have hMU : M ⊆ U := filter_subset _ _
  have hTS : T ⊆ S := inter_subset_inter_left (filter_subset _ _)
  have hQ2 : Q.card = 2 := by change (S \ T).card = 2; rw [card_sdiff_of_subset hTS,hWidth,hK5]
  have hM1 : M.card = 1 := by
    have he : H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0) = M := by ext z; simp [M,U,and_assoc]
    have hh := hIso
    rw [he] at hh
    exact hh
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have huO : u ∈ O := mem_sdiff.mpr ⟨huH,huJ⟩
  have huPos : 0 < bareContacts G H u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hvH,huv⟩⟩
  have hUC := card_sdiff_add_card_inter U J
  rw [inter_comm] at hUC
  change (U \ J).card + T.card = U.card at hUC
  change T.card = 5 at hK5
  change U.card = 6 at h6
  have hUOne : (U \ J).card ≤ 1 := by omega
  have hMT : M ⊆ T := by
    intro x hx
    obtain ⟨hxU,hx0⟩ := mem_filter.mp hx
    refine mem_inter.mpr ⟨?_,hxU⟩
    by_contra hxJ
    have he := card_le_one.mp hUOne x (mem_sdiff.mpr ⟨hxU,hxJ⟩) u (mem_sdiff.mpr ⟨huU,huJ⟩)
    subst x
    omega
  have hR4 : R.card = 4 := by
    change (T \ M).card = 4
    rw [card_sdiff_of_subset hMT,hK5,hM1]
  have hRdegree (x : Fin 67) (hx : x ∈ R) : bareContacts G H x = 1 := by
    obtain ⟨hxT,hxNotM⟩ := mem_sdiff.mp hx
    have hxU := (mem_inter.mp hxT).2
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    have hc := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP hxH hx8
    have hp : 0 < bareContacts G H x := by
      by_contra hn
      exact hxNotM (mem_filter.mpr ⟨hxU,by omega⟩)
    omega
  have hMsum : (∑ x ∈ M, bareContacts G H x) = 0 := by
    apply sum_eq_zero
    intro x hx
    exact (mem_filter.mp hx).2
  have hRsum : (∑ x ∈ R, bareContacts G H x) = 4 := by
    calc
      _ = ∑ _x ∈ R, (1 : ℕ) := sum_congr rfl hRdegree
      _ = 4 := by rw [sum_const,smul_eq_mul,hR4]
  have hTP := sum_sdiff (f := fun x => bareContacts G H x) hMT
  change (∑ x ∈ R, bareContacts G H x) + (∑ x ∈ M, bareContacts G H x) = ∑ x ∈ T, bareContacts G H x at hTP
  have hTsum : (∑ x ∈ T, bareContacts G H x) = 4 := by omega
  have hGrades := rank_twelve_no_p_six_one_isolate_raw89_terminal_grades_round4 ctx hH hAlpha hP h6
    huH hu8 hvH huv hJ hLocal hJ12 hvJ hWidth hR hK5 hD hRaw89 hIso
  have hQdegree (x : Fin 67) (hx : x ∈ Q) : bareContacts G H x = 4 := by
    have hxG := hGrades x hx
    obtain ⟨hc,hr⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [hr] at hc
    omega
  have hQsum : (∑ x ∈ Q, bareContacts G H x) = 8 := by
    calc
      _ = ∑ _x ∈ Q, (4 : ℕ) := sum_congr rfl hQdegree
      _ = 8 := by rw [sum_const,smul_eq_mul,hQ2]
  have hSQ := sum_sdiff (f := fun x => bareContacts G H x) hTS
  change (∑ x ∈ Q, bareContacts G H x) + (∑ x ∈ T, bareContacts G H x) = ∑ x ∈ S, bareContacts G H x at hSQ
  have hSsum : (∑ x ∈ S, bareContacts G H x) = 12 := by omega
  have hContactEq (x : Fin 67) (hxJ : x ∈ J) : bareContacts G H x = bareContacts G O x := by
    have he : H.filter (Bare G x) = O.filter (Bare G x) := by
      ext y
      simp only [O,mem_filter,mem_sdiff]
      constructor
      · rintro ⟨hyH,hxy⟩
        exact ⟨⟨hyH,fun hyJ => hJ hxJ hyJ hxy.1.ne hxy.1⟩,hxy⟩
      · rintro ⟨⟨hyH,_⟩,hxy⟩
        exact ⟨hyH,hxy⟩
    exact congrArg Finset.card he
  have hSO : (∑ x ∈ S, bareContacts G O x) = 12 := by
    calc
      _ = ∑ x ∈ S, bareContacts G H x := sum_congr rfl (fun x hx => (hContactEq x (mem_inter.mp hx).1).symm)
      _ = 12 := hSsum
  have hOS : (∑ z ∈ O, bareContacts G S z) = 12 := by rw [sum_bareContacts_comm]; exact hSO
  have huCap := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP huH hu8
  have huSPos : 0 < bareContacts G S u := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hvH⟩,huv⟩⟩
  have huSLe : bareContacts G S u ≤ bareContacts G H u := card_le_card (filter_subset_filter _ inter_subset_right)
  have huS1 : bareContacts G S u = 1 := by omega
  have hErase := sum_erase_add O (fun z => bareContacts G S z) huO
  have hOS11 : (∑ z ∈ O.erase u, bareContacts G S z) = 11 := by omega
  change S.card = 7 at hWidth
  have hOCard := card_sdiff_add_card_inter H J
  rw [inter_comm] at hOCard
  change O.card + S.card = H.card at hOCard
  have hO5 : (O.erase u).card = 5 := by rw [card_erase_of_mem huO]; omega
  have hExists : ∃ z ∈ O.erase u, 3 ≤ bareContacts G S z := by
    by_contra! hn
    have hb (z : Fin 67) (hz : z ∈ O.erase u) : bareContacts G S z ≤ 2 := by have hh := hn z hz; omega
    have hs := sum_le_sum hb
    rw [sum_const,smul_eq_mul,hO5] at hs
    omega
  obtain ⟨z,hz,hz3⟩ := hExists
  have hzLe : bareContacts G S z ≤ bareContacts G J z := card_le_card (filter_subset_filter _ inter_subset_left)
  exact ⟨z,hz,by omega⟩

#print axioms rank_twelve_no_p_six_one_isolate_raw89_high_excess_round4
end Erdos151.Order67
