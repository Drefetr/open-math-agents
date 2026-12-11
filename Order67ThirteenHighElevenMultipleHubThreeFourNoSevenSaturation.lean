import Order67ThirteenHighElevenMultipleHubNoCommonA
/-! Two three-spoke eleven hubs exceed their common-neighbor deficit allowance. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_two_hubs_three_four_no_seven_overlap_saturation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
            (hpq : p ≠ q)
    (hNo7 : ∀ s ∈ (H.filter (Bare G p)).filter (Bare G q), spokes G H s ≠ 7) :
    let S := H.filter (Bare G p)
    let C := S.filter (Bare G q)
    spokes G H q = 4 ∧ C.card + spokes G H p = 7 ∧
      (∑ x ∈ S, (7 - spokes G H x)) + spokes G H p = 7 ∧
      ∀ s ∈ C, 7 - spokes G H s = 1 := by
  let A := bareRow G p
  let S := H.filter (Bare G p)
  let C := S.filter (Bare G q)
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hEq : A ∩ H = S := by ext x; simp [A,S,bareRow,and_comm]
  have hHub := (rank_eleven_zero_grade_eleven_center_profile c hH hAlpha hZero hpH hp11 hEq).1
  unfold sevenDeficit at hHub
  rw [hEq] at hHub
  have hCommon := rank_eleven_grade_eleven_common_contacts_lower c hH hAlpha hpH hp11 hqH hq11
  rw [hM2] at hCommon
  change 11 ≤ C.card + spokes G H p + spokes G H q at hCommon
  have hEach (s : Fin 67) (hs : s ∈ C) : 1 ≤ 7 - spokes G H s := by
    have hsS := (mem_filter.mp hs).1
    have hsH := (mem_filter.mp hsS).1
    have hsCap : spokes G H s ≤ 7 := by
      have hh := c.spokesCap s hsH
      by_contra hn
      have hi : 0 < (isolates G H).card := card_pos.mpr ⟨s,mem_filter.mpr ⟨hsH,by omega⟩⟩
      omega
    have hsNe := hNo7 s hs
    omega
  have hSum := sum_le_sum (s := C) (f := fun _ => (1 : ℕ)) hEach
  simp only [sum_const,smul_eq_mul,one_mul] at hSum
  have hSub := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
    (filter_subset (Bare G q) S) (fun _ _ _ => Nat.zero_le _)
  change (∑ x ∈ C, (7 - spokes G H x)) ≤ ∑ x ∈ S, (7 - spokes G H x) at hSub
  have hq4eq : spokes G H q = 4 := by omega
  have hCeq : C.card + spokes G H p = 7 := by omega
  have hDefEq : (∑ x ∈ S, (7 - spokes G H x)) + spokes G H p = 7 := by omega
  have hCsum : (∑ x ∈ C, (7 - spokes G H x)) = C.card := by omega
  have hEachEq (s : Fin 67) (hs : s ∈ C) : 7 - spokes G H s = 1 := by
    have hErase := sum_erase_add (s := C) (f := fun x => 7 - spokes G H x) hs
    have hRest := sum_le_sum (s := C.erase s) (f := fun _ => (1 : ℕ))
      (fun x hx => hEach x (mem_of_mem_erase hx))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hs] at hRest
    have hsPos := hEach s hs
    have hCpos : 1 ≤ C.card := card_pos.mpr ⟨s,hs⟩
    omega
  change spokes G H q = 4 ∧ C.card + spokes G H p = 7 ∧
    (∑ x ∈ S, (7 - spokes G H x)) + spokes G H p = 7 ∧
    ∀ s ∈ C, 7 - spokes G H s = 1
  exact ⟨hq4eq,hCeq,hDefEq,hEachEq⟩
#print axioms rank_eleven_two_hubs_three_four_no_seven_overlap_saturation
end Erdos151.Order67
