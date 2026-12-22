import Order67TwelveHighElevenInitial
import Order67TwelveHighTwelveNoEight
import Order67ElevenHighTenSixBranch

/-! The initial grade restrictions at independence eleven without eight-spoke highs. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective low_bare_contacts_after_enlargement step_high_bound
  center_omitted_of_positive_low_bare_contacts)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (sevenSpokeLoss)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private def Context.upper (c : Context G H) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) :
    TwelveHighUpper.Context G H where
  many := ⟨c.fourFree, c.no14, by rw [c.twelve]; decide, c.lowGrade,
    fun v hv => (hSpokes v hv).trans (by decide)⟩
  twelve := c.twelve
  alpha := by rw [c.eleven]; decide

open Classical in
private theorem selected_spokes_eq_seven {I : Finset (Fin 67)}
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hLoss : sevenSpokeLoss G H I = 0) {v : Fin 67} (hv : v ∈ I ∩ H) :
    spokes G H v = 7 := by
  have hOne := single_le_sum (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) hv
  change 7 - spokes G H v ≤ sevenSpokeLoss G H I at hOne
  have := hSpokes v (mem_inter.mp hv).2
  omega

open Classical in
theorem Context.seven_eleven_spokes_le_four (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) {u : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 11) : spokes G H u ≤ 4 := by
  by_contra! hMany
  let B := bareRow G u
  have hB11 : B.card = 11 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hLocal := ordinary_local_of_maximum_independent hB (hB11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  have hMark := (c.upper hSpokes).no_eight_marked_budget hSpokes hB (mem_sdiff.mpr ⟨hu, huB⟩)
  have hKeep := TwelveHighUpper.bare_row_low_contacts (G := G) (H := H) (u := u)
  change spokes G H u ≤ bareContacts G (B \ H) u at hKeep
  have hLoss : sevenSpokeLoss G H B = 0 := by omega
  have hHigh := independent_bare_sum_high_low_cap (I := B) c.lowGrade (fun v hv =>
    c.seven_spoke_grade_at_most_nine (mem_inter.mp hv).2 (selected_spokes_eq_seven hSpokes hLoss hv))
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hPart := card_sdiff_add_card_inter B H
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hCenter : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    rw [filter_eq_self.mpr hOld, hB11]
  have hRaw := centered_excess hB huB
  omega

open Classical in
theorem Context.seven_ten_spokes_le_five (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) {u : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 10) : spokes G H u ≤ 5 := by
  by_contra! hMany
  have hs : spokes G H u = 6 := by
    have hCap := hSpokes u hu
    by_contra hNot
    have := c.seven_spoke_grade_at_most_nine hu (by omega)
    omega
  let B := bareRow G u
  let S := B ∩ H
  have hB10 : B.card = 10 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hKeep := TwelveHighUpper.bare_row_low_contacts (G := G) (H := H) (u := u)
  change spokes G H u ≤ bareContacts G (B \ H) u at hKeep
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change S.card + spokes G H u = bareDegree G u at hCut
  have hS4 : S.card = 4 := by omega
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hCenter : bareContacts G B u = 10 := by
    change (B.filter (Bare G u)).card = 10
    rw [filter_eq_self.mpr hOld, hB10]
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNot
    have hSize := hStep.size
    have hWidth := step_high_bound (H := H) hStep
    change (J ∩ H).card ≤ S.card + 2 at hWidth
    have hKeepJ := low_bare_contacts_after_enlargement (H := H) u hStep
    have huJ := center_omitted_of_positive_low_bare_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
    have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
    have hTotal := (ElevenHighThirteen.retained_center_contact hOld hJ hChain (by omega)).2
    change B.card - 1 ≤ bareContacts G J u at hTotal
    have hJ11 : J.card = 11 := by omega
    have hMax := ordinary_local_of_maximum_independent hJ (hJ11.trans c.eleven.symm)
    have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hMax hJ11
    have hMark := (c.upper hSpokes).no_eight_marked_budget hSpokes hJ (mem_sdiff.mpr ⟨hu, huJ⟩)
    have hLoss : sevenSpokeLoss G H J = 0 := by omega
    have hCap := independent_bare_sum_high_low_cap (I := J) c.lowGrade (fun v hv =>
      c.seven_spoke_grade_at_most_nine (mem_inter.mp hv).2 (selected_spokes_eq_seven hSpokes hLoss hv))
    have hPart := card_sdiff_add_card_inter J H
    have hRaw := centered_excess hJ huJ
    omega
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  have hMark := (c.upper hSpokes).no_eight_marked_budget hSpokes hB (mem_sdiff.mpr ⟨hu, huB⟩)
  have hRaw := centered_excess hB huB
  have hPart := card_sdiff_add_card_inter B H
  change (B \ H).card + S.card = B.card at hPart
  let T := S.filter fun v => bareDegree G v = 11
  have hT : T.Nonempty := by
    by_contra hEmpty
    have hCap := independent_bare_sum_high_low_cap (I := B) c.lowGrade (fun v hv => by
      have hTop := (bare_degree_le_independence_number G v).trans_eq c.eleven
      have hNot : bareDegree G v ≠ 11 := fun he => hEmpty ⟨v, mem_filter.mpr ⟨hv, he⟩⟩
      show bareDegree G v ≤ 10
      omega)
    change _ ≤ 5 * (B \ H).card + 10 * S.card at hCap
    omega
  have hEach (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v + (if bareDegree G v = 11 then 1 else 0) ≤ 9 + (7 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hSpoke := hSpokes v hvH
    have hTop := (bare_degree_le_independence_number G v).trans_eq c.eleven
    split
    · have := c.seven_eleven_spokes_le_four hSpokes hvH (by assumption)
      omega
    · by_cases hv7 : spokes G H v = 7
      · have := c.seven_spoke_grade_at_most_nine hvH hv7
        omega
      · omega
  have hHigh := sum_le_sum hEach
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hHigh
  change (∑ v ∈ S, bareDegree G v) + T.card ≤ S.card * 9 + sevenSpokeLoss G H B at hHigh
  have hCount := card_pos.mpr hT
  have hCap := (c.upper hSpokes).many.raw_partition_bound B
  change _ ≤ 5 * (B \ H).card + ∑ v ∈ S, bareDegree G v at hCap
  omega

#print axioms Context.seven_eleven_spokes_le_four
#print axioms Context.seven_ten_spokes_le_five

end Erdos151.Order67.TwelveHighEleven
