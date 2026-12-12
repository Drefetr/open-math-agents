import Order67ThirteenHighTwelveLocalEndpointBudget
import Order67ThirteenHighTwelveSevenSpokeArithmetic

/-! Graph-level inactive (11,6) endpoint exclusion for Generalisation 03. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow bare_row_cut)
open LocalEndpoint
open LocalEndpoint.Endpoint
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

def InactiveMark (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (u : Fin 67) : Prop :=
  ∀ y ∈ H.filter (fun y => spokes G H y = 8), ¬ Bare G u y

/-- The selected grade sum has the seven-spoke envelope, with mark points
accounted for once in the mark count and zero deficit. -/
theorem endpoint_raw_plus_marks_cap
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (e : Endpoint G H I) :
    e.raw + e.markCount ≤ 5 * e.J.card + 5 * e.width + e.deficit := by
  let S := e.J ∩ H
  have hPoint : ∀ x ∈ S,
      bareDegree G x + (if spokes G H x = 8 then 1 else 0) ≤
        10 + (7 - spokes G H x) := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hEnv := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
    by_cases h8 : spokes G H x = 8
    · simp [h8] at hEnv ⊢
      omega
    · have hCap := ctx.spokesCap x hxH
      have h7 : spokes G H x ≤ 7 := by omega
      simp [h8]
      omega
  have hHighPoint := sum_le_sum (s := S) hPoint
  have hMarks : (∑ x ∈ S, (if spokes G H x = 8 then 1 else 0)) = e.markCount := by
    have hSet : S.filter (fun x => spokes G H x = 8) = e.J ∩ e.marks := by
      ext x
      simp [S, Endpoint.marks, and_assoc, and_left_comm, and_comm]
    rw [← sum_filter, hSet]
    simp [Endpoint.markCount]
  have hHighCap :
      (∑ x ∈ S, bareDegree G x) + e.markCount ≤ 10 * S.card + e.deficit := by
    have hsum := hHighPoint
    rw [sum_add_distrib, hMarks] at hsum
    have hRhs : (∑ x ∈ S, (10 + (7 - spokes G H x))) = 10 * S.card + e.deficit := by
      rw [sum_add_distrib, sum_const, smul_eq_mul]
      simp [S, Endpoint.deficit, Nat.mul_comm]
    rw [hRhs] at hsum
    exact hsum
  have hSplit0 := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
  change (∑ x ∈ e.J \ (e.J ∩ H), bareDegree G x) +
      (∑ x ∈ S, bareDegree G x) = e.raw at hSplit0
  rw [sdiff_inter_self_left] at hSplit0
  have hLowCap : (∑ x ∈ e.J \ H, bareDegree G x) ≤ 5 * (e.J \ H).card := by
    calc
      _ ≤ ∑ x ∈ e.J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (e.J \ H).card := by simp [Nat.mul_comm]
  have hCard : (e.J \ H).card + S.card = e.J.card := by
    simpa [S] using card_sdiff_add_card_inter e.J H
  rw [← hSplit0]
  calc
    (∑ x ∈ e.J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) + e.markCount
        ≤ 5 * (e.J \ H).card + (10 * S.card + e.deficit) := by omega
    _ = 5 * e.J.card + 5 * S.card + e.deficit := by omega
    _ = 5 * e.J.card + 5 * e.width + e.deficit := by rfl

/-- An inactive grade-eleven six-spoke root is impossible. The terminal
endpoint either has order eleven, contradicting the numerical profile, or has
full high gain; then five old unmarked neighbors leave only two new slots for
marks, contradicting the forced three selected marks. -/
theorem inactive_eleven_six_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) {u : Fin 67}
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu6 : spokes G H u = 6)
    (huInactive : InactiveMark G H u) : False := by
  let I := bareRow G u
  have hI : G.IsIndepSet I := TwelveHighUpper.bare_row_independent u
  have hIcard : I.card = 11 := (TwelveHighUpper.bare_row_card (G := G) u).trans hu11
  let e : Endpoint G H I := Classical.choice (LocalEndpoint.exists_endpoint (H := H) hI)
  have hSize := e.size
  have hMax := e.independent.card_le_indepNum.trans_eq hAlpha
  have hSteps : e.steps ≤ 1 := by change e.J.card ≤ 12 at hMax; rw [hSize, hIcard] at hMax; omega
  have hNlo : 11 ≤ e.J.card := by rw [hSize, hIcard]; omega
  have hNhi : e.J.card ≤ 12 := hMax
  have hFloorCases := e.floor_cases (by omega) hAlpha
  have hCases : (e.J.card = 11 ∧ e.floor = 74) ∨ (e.J.card = 12 ∧ e.floor = 84) := by
    rcases hFloorCases with h9 | h10 | h11 | h12
    · omega
    · omega
    · exact Or.inl h11
    · exact Or.inr h12
  have hBounds := e.bare_row_bounds
  have hWidth : e.width + 17 ≤ 2 * e.J.card := by
    rcases hBounds with ⟨hsize, hwidth, _, _⟩
    omega
  have huNotJ : u ∉ e.J := by
    intro huJ
    have hRet := e.retains_contacts I (Subset.rfl)
    have hIempty : (I ∩ e.J).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxI,hxJ⟩ := mem_inter.mp hx
      have hux : G.Adj u x := (mem_filter.mp hxI).2.1
      exact e.independent huJ hxJ (by
        intro heq
        subst x
        exact G.irrefl hux) hux
    rw [hIcard, hIempty] at hRet
    omega
  have hRootFloor := e.raw_root_floor ctx huH huNotJ
  have hContactLower : 11 ≤ e.totalContacts u + e.steps := by
    rcases hBounds with ⟨_, _, _, htotal⟩
    omega
  have hRaw : e.floor + 20 ≤ e.raw + e.J.card := by
    rw [hSize, hIcard]
    have hq : 20 ≤ e.totalContacts u - 2 + (11 + e.steps) := by omega
    omega
  have hBudget := e.marked_budget ctx hH hAlpha hP huH huNotJ
  have hRetLow : 6 ≤ e.retainedLow u + e.steps := by
    rcases hBounds with ⟨_, _, hlow, _⟩
    omega
  have hRootBudget : e.floor + e.marks.card + 17 + e.deficit + e.lowExcess ≤
      6 * e.J.card + 26 + 2 * e.markCount := by
    have hBudget' : e.floor + e.marks.card + e.retainedLow u + e.deficit + e.lowExcess ≤
        5 * e.J.card + 26 + 2 * e.markCount := by simpa [hu6] using hBudget
    have hRet' : 17 ≤ e.J.card + e.retainedLow u := by
      rw [hSize, hIcard]
      omega
    omega
  have hRawCap := endpoint_raw_plus_marks_cap ctx hH hAlpha hP e
  have hCap : e.raw + e.markCount + (5 * e.J.card + 5 * e.width + e.deficit -
      (e.raw + e.markCount)) = 5 * e.J.card + 5 * e.width + e.deficit := by
    omega
  let η := 5 * e.J.card + 5 * e.width + e.deficit - (e.raw + e.markCount)
  have hCapEq : e.raw + e.markCount + η = 5 * e.J.card + 5 * e.width + e.deficit := by
    dsimp [η]
    omega
  have hKle : e.markCount ≤ e.marks.card := by
    exact card_le_card (inter_subset_right)
  have hShape := SevenSpokes.eleven_six_shape hCases hWidth hKle hRaw hCapEq hRootBudget
  rcases hShape with ⟨hN, hS, hMk, hDelta, hEta, hLam⟩
  have hAcard : (I ∩ H).card = 5 := by
    have hcut := (bare_row_cut (G := G) (H := H) u).1
    change (I ∩ H).card + spokes G H u = bareDegree G u at hcut
    omega
  have hAkeep : I ∩ H ⊆ e.J := by
    have hStepsEq : e.steps = 1 := by rw [hSize, hIcard] at hN; omega
    rcases hBounds with ⟨_, hwidth, _, _⟩
    have hwidth' : e.width + ((I ∩ H) \ e.J).card + 6 ≤ 11 + 2 * e.steps := by
      simpa [I, hu6, hu11] using hwidth
    have hLost : ((I ∩ H) \ e.J).card = 0 := by rw [hS] at hwidth'; omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  have hAmarkDisjoint : Disjoint (I ∩ H) e.marks := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxMark
    have hxI := (mem_inter.mp hxA).1
    have hxBare := (mem_filter.mp hxI).2
    exact huInactive x (mem_filter.mpr ⟨(mem_inter.mp hxA).2, (mem_filter.mp hxMark).2⟩) hxBare
  have hSelectedMarksSub : e.J ∩ e.marks ⊆ (e.J ∩ H) \ (I ∩ H) := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxM := (mem_inter.mp hx).2
    have hxH := (mem_filter.mp hxM).1
    have hxNotA : x ∉ I ∩ H := by
      intro hxA
      exact (Finset.disjoint_left.mp hAmarkDisjoint) hxA hxM
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hxNotA⟩
  have hSlots : ((e.J ∩ H) \ (I ∩ H)).card ≤ 2 := by
    have hCard := card_sdiff_add_card_inter (e.J ∩ H) (I ∩ H)
    have hSub : I ∩ H ⊆ e.J ∩ H := by
      intro x hx
      exact mem_inter.mpr ⟨hAkeep hx,(mem_inter.mp hx).2⟩
    have hInter : (e.J ∩ H) ∩ (I ∩ H) = I ∩ H := by
      exact inter_eq_right.mpr hSub
    rw [hInter,hAcard] at hCard
    have hS' : (e.J ∩ H).card = 7 := by simpa [Endpoint.width] using hS
    omega
  have hKsmall : e.markCount ≤ 2 := by
    have hCard : e.markCount = (e.J ∩ e.marks).card := rfl
    rw [hCard]
    exact (card_le_card hSelectedMarksSub).trans hSlots
  omega

#print axioms endpoint_raw_plus_marks_cap
#print axioms inactive_eleven_six_impossible
end Erdos151.Order67.SevenSpokes
