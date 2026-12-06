import Order67TwelveHighTwelveNoEightSeven
import Order67TwelveHighUpperIsolation
import Order67AtMostFiveHighCommon

/-! A bare-degree-eleven center cannot occur at independence twelve without eight-spoke highs. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split step_high_bound)
open ManyHigh (bareRow)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_reverse {v w : Fin 67} (h : Bare G v w) : Bare G w v :=
  ⟨h.1.symm, fun ⟨x, hxw, hxv⟩ => h.2 ⟨x, hxv, hxw⟩⟩

open Classical in
private theorem seven_spoke_has_at_most_one_high
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {v : Fin 67} (hv : v ∈ H) (hs : spokes G H v = 7) : bareContacts G H v ≤ 1 := by
  have := hSeven v hv hs
  have := bare_grade_spoke_split (G := G) (H := H) v
  omega

open Classical in
private theorem high_bare_neighbor_unique
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {v x y : Fin 67} (hv : v ∈ H) (hs : spokes G H v = 7) (hx : x ∈ H) (hy : y ∈ H)
    (hvx : Bare G v x) (hvy : Bare G v y) : x = y := by
  exact card_le_one.mp (seven_spoke_has_at_most_one_high hSeven hv hs) x (mem_filter.mpr ⟨hx, hvx⟩)
    y (mem_filter.mpr ⟨hy, hvy⟩)

open Classical in
private theorem Context.eleven_center_remaining_highs_are_seven (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {p : Fin 67} (hp : p ∈ H) (hp11 : bareDegree G p = 11) (hpLow : spokes G H p ≤ 2) :
    let S := H.filter (Bare G p)
    let W := H \ insert p S
    W.card ≤ 2 ∧ ∀ w ∈ W, spokes G H w = 7 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hSize := hMax.card_eq.trans hAlpha
  let M := H.filter (fun v => spokes G H v = 7)
  have hM : I ∩ H = M := (c.no_eight_maximum_high_support hAlpha hSpokes hSeven hI hSize).1
  have hSat (v : Fin 67) (hv : v ∈ H) (hvM : v ∉ M) : 2 ≤ bareContacts G M v := by
    have hvI : v ∉ I := fun h => hvM (hM ▸ mem_inter.mpr ⟨h, hv⟩)
    rw [← hM]
    exact c.no_eight_twelve_cut_saturated hSpokes hAlpha hI hSize (mem_sdiff.mpr ⟨hv, hvI⟩)
  have hpM : p ∉ M := fun h => by have := (mem_filter.mp h).2; omega
  have hpS : p ∉ S := fun h => G.irrefl (mem_filter.mp h).2.1
  have hS : G.IsIndepSet S := bareNeighbors_independent G H p
  have hW2 : W.card ≤ 2 := by
    have hCut := bare_grade_spoke_split (G := G) (H := H) p
    change bareDegree G p = spokes G H p + S.card at hCut
    change (H \ insert p S).card ≤ 2
    rw [card_sdiff_of_subset (insert_subset hp (filter_subset _ _)), card_insert_of_notMem hpS, c.twelve]
    omega
  refine ⟨hW2, ?_⟩
  suffices hAll : W ⊆ M by
    exact fun w hw => (mem_filter.mp (hAll hw)).2
  by_cases hSM : S ⊆ M
  · intro w hw
    by_contra hwM
    have hwH := (mem_sdiff.mp hw).1
    have hCount := hSat w hwH hwM
    have hSub : M.filter (Bare G w) ⊆ W.erase w := by
      intro x hx
      obtain ⟨hxM, hwx⟩ := mem_filter.mp hx
      have hxH := (mem_filter.mp hxM).1
      have hxNe : x ≠ p := fun h => hpM (h ▸ hxM)
      have hxS : x ∉ S := by
        intro hxS
        have hxp := bare_reverse (mem_filter.mp hxS).2
        have hEq := high_bare_neighbor_unique hSeven hxH (mem_filter.mp (hSM hxS)).2 hwH hp (bare_reverse hwx) hxp
        exact (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inl hEq))
      exact mem_erase.mpr ⟨hwx.1.ne.symm, mem_sdiff.mpr ⟨hxH, fun h => (mem_insert.mp h).elim hxNe hxS⟩⟩
    have hUpper := card_le_card hSub
    rw [card_erase_of_mem hw] at hUpper
    change bareContacts G M w ≤ _ at hUpper
    omega
  · have hExists : ∃ z ∈ S, z ∉ M := by
      by_contra! hNot
      exact hSM (fun {v} hv => hNot v hv)
    obtain ⟨z, hzS, hzM⟩ := hExists
    have hCount := hSat z (mem_filter.mp hzS).1 hzM
    have hSub : M.filter (Bare G z) ⊆ W := by
      intro v hv
      obtain ⟨hvM, hzv⟩ := mem_filter.mp hv
      exact mem_sdiff.mpr ⟨(mem_filter.mp hvM).1, fun h => (mem_insert.mp h).elim
        (fun he => hpM (he ▸ hvM)) (fun hvS => hS hzS hvS hzv.1.ne hzv.1)⟩
    have hBack : W.card ≤ (M.filter (Bare G z)).card := by
      change 2 ≤ (M.filter (Bare G z)).card at hCount
      omega
    rw [← eq_of_subset_of_card_le hSub hBack]
    exact filter_subset _ _

open Classical in
private theorem star_crossings_le_four
    {I : Finset (Fin 67)} {p : Fin 67} (hp : p ∈ H) (hpI : p ∉ I)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hW : let W := H \ insert p (H.filter (Bare G p)); W.card ≤ 2 ∧ ∀ w ∈ W, spokes G H w = 7) :
    (∑ w ∈ H \ I, min (bareContacts G (I ∩ H) w) 2) ≤ 4 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := I ∩ H
  let U := (H \ I).erase p
  let X := W \ I
  let Y := I ∩ W
  change W.card ≤ 2 ∧ ∀ w ∈ W, spokes G H w = 7 at hW
  have hS : G.IsIndepSet S := bareNeighbors_independent G H p
  have hXU : X ⊆ U := by
    intro w hw
    obtain ⟨hwW, hwI⟩ := mem_sdiff.mp hw
    exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hwW).2 (mem_insert.mpr (Or.inl h)),
      mem_sdiff.mpr ⟨(mem_sdiff.mp hwW).1, hwI⟩⟩
  have hWOne (w : Fin 67) (hw : w ∈ W) : bareContacts G H w ≤ 1 :=
    seven_spoke_has_at_most_one_high hSeven (mem_sdiff.mp hw).1 (hW.2 w hw)
  have hSub {v : Fin 67} (hvH : v ∈ H) (hvp : v ≠ p) (hvW : v ∉ W) : v ∈ S := by
    by_contra hNo
    exact hvW (mem_sdiff.mpr ⟨hvH, fun h => (mem_insert.mp h).elim hvp hNo⟩)
  have hOld (w : Fin 67) (hw : w ∈ U \ X) : bareContacts G T w = bareContacts G Y w := by
    obtain ⟨hwU, hwX⟩ := mem_sdiff.mp hw
    obtain ⟨hwp, hwOut⟩ := mem_erase.mp hwU
    obtain ⟨hwH, hwI⟩ := mem_sdiff.mp hwOut
    have hwS := hSub hwH hwp (fun h => hwX (mem_sdiff.mpr ⟨h, hwI⟩))
    change (T.filter (Bare G w)).card = (Y.filter (Bare G w)).card
    congr 1
    ext v
    simp only [mem_filter, T, Y, mem_inter]
    constructor
    · rintro ⟨⟨hvI, hvH⟩, hwv⟩
      refine ⟨⟨hvI, ?_⟩, hwv⟩
      by_contra hvW
      have hvS := hSub hvH (fun h => hpI (h ▸ hvI)) hvW
      exact hS hwS hvS hwv.1.ne hwv.1
    · rintro ⟨⟨hvI, hvW⟩, hwv⟩
      exact ⟨⟨hvI, (mem_sdiff.mp hvW).1⟩, hwv⟩
  let f (w : Fin 67) := min (bareContacts G T w) 2
  have hX : (∑ w ∈ X, f w) ≤ X.card := by
    have hEach (w : Fin 67) (hw : w ∈ X) : f w ≤ 1 := by
      have hLe : bareContacts G T w ≤ bareContacts G H w := card_le_card (filter_subset_filter _ inter_subset_right)
      exact (min_le_left _ _).trans (hLe.trans (hWOne w (mem_sdiff.mp hw).1))
    simpa using sum_le_sum hEach
  have hY : (∑ w ∈ U \ X, f w) ≤ Y.card := by
    calc
      _ ≤ ∑ w ∈ U \ X, bareContacts G Y w := sum_le_sum fun w hw => by
        exact (min_le_left _ _).trans_eq (hOld w hw)
      _ = ∑ w ∈ Y, bareContacts G (U \ X) w := sum_bareContacts_comm _ _
      _ ≤ Y.card := by
        have hUH : U \ X ⊆ H := sdiff_subset.trans ((erase_subset _ _).trans sdiff_subset)
        have hEach (w : Fin 67) (hw : w ∈ Y) : bareContacts G (U \ X) w ≤ 1 :=
          (card_le_card (filter_subset_filter _ hUH)).trans (hWOne w (mem_inter.mp hw).2)
        simpa using sum_le_sum hEach
  have hSplit := sum_sdiff (f := f) hXU
  have hWhole := sum_erase_add (H \ I) f (mem_sdiff.mpr ⟨hp, hpI⟩)
  change (∑ w ∈ U, f w) + f p = _ at hWhole
  have hCut := card_sdiff_add_card_inter W I
  rw [inter_comm W I] at hCut
  change X.card + Y.card = W.card at hCut
  have hP : f p ≤ 2 := min_le_right _ _
  change (∑ w ∈ H \ I, f w) ≤ 4
  omega

open Classical in
private theorem Context.star_selected_center_width_and_raw (c : Context G H)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} {p : Fin 67} (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hpI : p ∈ I) (hI : G.IsIndepSet I)
    (hW : let W := H \ insert p (H.filter (Bare G p)); W.card ≤ 2 ∧ ∀ w ∈ W, spokes G H w = 7) :
    (I ∩ H).card ≤ 3 ∧ (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 3 * (I ∩ H).card + 3 := by
  let W := H \ insert p (H.filter (Bare G p))
  let T := I ∩ H
  change W.card ≤ 2 ∧ ∀ w ∈ W, spokes G H w = 7 at hW
  have hSub : T.erase p ⊆ W := by
    intro w hw
    obtain ⟨hne, hwT⟩ := mem_erase.mp hw
    obtain ⟨hwI, hwH⟩ := mem_inter.mp hwT
    exact mem_sdiff.mpr ⟨hwH, fun h => (mem_insert.mp h).elim hne
      (fun h => hI hpI hwI hne.symm (mem_filter.mp h).2.1)⟩
  have hpT : p ∈ T := mem_inter.mpr ⟨hpI, hp⟩
  have hPart := card_erase_add_one hpT
  have hSize := card_le_card hSub
  have hOthers := sum_le_sum (s := T.erase p) (g := fun _ => 8) (fun v hv =>
    hSeven v (mem_inter.mp (mem_of_mem_erase hv)).2 (hW.2 v (hSub hv)))
  rw [sum_const, smul_eq_mul] at hOthers
  have hSum := sum_erase_add T (bareDegree G) hpT
  have hRaw := c.many.raw_partition_bound I
  have hCut := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCut
  change _ ≤ 5 * (I \ H).card + ∑ v ∈ T, bareDegree G v at hRaw
  change T.card ≤ 3 ∧ _ ≤ 5 * I.card + 3 * T.card + 3
  omega

open Classical in
private theorem star_other_high_grade_le_nine
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {p : Fin 67}
    (hW : let W := H \ insert p (H.filter (Bare G p)); W.card ≤ 2 ∧ ∀ w ∈ W, spokes G H w = 7)
    {v : Fin 67} (hv : v ∈ H) (hvp : v ≠ p) : bareDegree G v ≤ 9 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  change W.card ≤ 2 ∧ ∀ w ∈ W, spokes G H w = 7 at hW
  by_cases hv7 : spokes G H v = 7
  · exact (hSeven v hv hv7).trans (by decide)
  have hvS : v ∈ S := by
    by_contra hNo
    have hvW : v ∈ W := mem_sdiff.mpr ⟨hv, fun h => (mem_insert.mp h).elim hvp hNo⟩
    exact hv7 (hW.2 v hvW)
  have hS : G.IsIndepSet S := bareNeighbors_independent G H p
  have hSub : H.filter (Bare G v) ⊆ insert p W := by
    intro w hw
    obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
    by_cases hwp : w = p
    · exact mem_insert.mpr (Or.inl hwp)
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hwH, fun h => (mem_insert.mp h).elim hwp
        (fun h => hS hvS h hvw.1.ne hvw.1)⟩)
  have hCap := (card_le_card hSub).trans (card_insert_le _ _)
  change bareContacts G H v ≤ W.card + 1 at hCap
  have hSplit := bare_grade_spoke_split (G := G) (H := H) v
  have hSpoke := hSpokes v hv
  omega

open Classical in
private theorem Context.star_no_ten_width_four (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {p : Fin 67} (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hW : let W := H \ insert p (H.filter (Bare G p)); W.card ≤ 2 ∧ ∀ w ∈ W, spokes G H w = 7)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ10 : J.card = 10) (hWidth : (J ∩ H).card ≤ 4) : False := by
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hJ
  have hSize := (enlargement_chain_bounds hChain).1
  have hWi := enlargement_chain_high_count (H := H) hChain
  have hMax := hI.card_le_indepNum.trans_eq hAlpha
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCases : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  by_cases hpI : p ∈ I
  · obtain ⟨hT, hCap⟩ := c.star_selected_center_width_and_raw hSeven hp hp11 hpI hI hW
    rcases hCases with h | h | h <;> simp [ElevenHighThirteen.rankFloor, h] at hFloor <;> omega
  · have hCross := star_crossings_le_four hp hpI hSeven hW
    have hPart := card_sdiff_add_card_inter I H
    have hLow : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := I \ H) (g := fun _ => 5)
        (fun v hv => c.many.lowGrade v (mem_sdiff.mp hv).2)
    have hHigh : (∑ v ∈ I ∩ H, spokes G H v) ≤ 7 * (I ∩ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := I ∩ H) (g := fun _ => 7)
        (fun v hv => hSpokes v (mem_inter.mp hv).2)
    have hEff := effective_sum_le_capped_high_contacts (H := H) hI
    change effective G I ≤ (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ I ∩ H, spokes G H v) +
      ∑ w ∈ H \ I, min (bareContacts G (I ∩ H) w) 2 at hEff
    rcases hCases with h | h | h <;> simp [ElevenHighThirteen.rankFloor, h] at hFloor <;> omega

open Classical in
private theorem Context.star_no_nine_retaining_seven (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {p : Fin 67} (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hW : let W := H \ insert p (H.filter (Bare G p)); W.card ≤ 2 ∧ ∀ w ∈ W, spokes G H w = 7)
    {J : Finset (Fin 67)} {v : Fin 67} (hJ : G.IsIndepSet J) (hJ9 : J.card = 9)
    (hWidth : (J ∩ H).card ≤ 2) (hKeep : 7 ≤ bareContacts G J v) : False := by
  have hLocal : OrdinaryLocal G J := by
    by_contra hNo
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hNo
    have hSize := hStep.size
    have hWi := step_high_bound (H := H) hStep
    exact c.star_no_ten_width_four hAlpha hSpokes hSeven hp hp11 hW hK (by omega) (by omega)
  have hvJ : v ∉ J := by
    intro hvJ
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < bareContacts G J v)
    obtain ⟨hwJ, hvw⟩ := mem_filter.mp hw
    exact hJ hvJ hwJ hvw.1.ne hvw.1
  have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine c.many.fourFree c.many.no14 hJ hLocal hJ9
  have hCenter := centered_raw_bound hJ hvJ
  by_cases hpJ : p ∈ J
  · have hRaw := (c.star_selected_center_width_and_raw hSeven hp hp11 hpJ hJ hW).2
    omega
  · have hRaw := independent_bare_sum_high_low_cap (I := J) c.many.lowGrade (r := 9) (fun w hw =>
      star_other_high_grade_le_nine hSpokes hSeven (p := p) hW (mem_inter.mp hw).2
        (fun h => hpJ (h ▸ (mem_inter.mp hw).1)))
    have hCut := card_sdiff_add_card_inter J H
    omega

open Classical in
private theorem ordinary_private_count_with_exception_set {A W : Finset (Fin 67)} (hFourFree : G.CliqueFree 4)
    (hClique : ∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
      x ∉ W → y ∉ W → x ≠ y → G.Adj x y) :
    ((univ \ A).filter fun x => (A.filter (G.Adj x)).card = 1).card ≤ 2 * A.card + W.card := by
  let F := (univ \ A).filter fun x => (A.filter (G.Adj x)).card = 1
  let U := (univ \ A) \ W
  have hCap (a : Fin 67) (ha : a ∈ A) : (AtMostFiveHigh.fiber G A U a).card ≤ 2 := by
    apply AtMostFiveHigh.fiber_card_le_two hFourFree
    intro x hx y hy hne
    have hxU := (mem_filter.mp hx).1
    have hyU := (mem_filter.mp hy).1
    exact hClique a ha x y
      (AtMostFiveHigh.fiber_private hx (mem_sdiff.mp (mem_sdiff.mp hxU).1).2)
      (AtMostFiveHigh.fiber_private hy (mem_sdiff.mp (mem_sdiff.mp hyU).1).2)
      (mem_sdiff.mp hxU).2 (mem_sdiff.mp hyU).2 hne
  have hTotal := sum_le_sum hCap
  rw [AtMostFiveHigh.sum_fiber_sizes, sum_const, smul_eq_mul] at hTotal
  have hEq : AtMostFiveHigh.oneContact G A U = F \ W := by
    ext v
    simp only [AtMostFiveHigh.oneContact, AtMostFiveHigh.ordinaryContacts, U, F, mem_sdiff, mem_filter]
    tauto
  rw [hEq] at hTotal
  have hPart := card_sdiff_add_card_inter F W
  have hExceptions : (F ∩ W).card ≤ W.card := card_le_card inter_subset_right
  change F.card ≤ 2 * A.card + W.card
  omega

open Classical in
theorem Context.no_eight_grade_le_ten (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    {p : Fin 67} (hp : p ∈ H) : bareDegree G p ≤ 10 := by
  by_contra! hGrade
  have hpCap := c.no_eight_grade_le_eleven hSpokes hAlpha hp
  have hp11 : bareDegree G p = 11 := by omega
  have hpLow := c.no_eight_grade_eleven_spokes_le_two hAlpha hSpokes hSeven hEleven hp hp11
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  have hW : W.card ≤ 2 ∧ ∀ w ∈ W, spokes G H w = 7 :=
    c.eleven_center_remaining_highs_are_seven hAlpha hSpokes hSeven hp hp11 hpLow
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  let M := H.filter fun v => spokes G H v = 7
  obtain ⟨hM, hMSize⟩ := c.no_eight_maximum_high_support hAlpha hSpokes hSeven hMax.isIndepSet
    (hMax.card_eq.trans hAlpha)
  change I ∩ H = M at hM
  rw [hM] at hMSize
  have hpM : p ∉ M := fun h => by have := (mem_filter.mp h).2; omega
  have hExists : ∃ v ∈ S, v ∈ M := by
    by_contra! hNo
    have hSub : M ⊆ W := fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp hv).1,
      fun h => (mem_insert.mp h).elim (fun he => hpM (he ▸ hv)) (fun h => hNo v h hv)⟩
    have hCap := (card_le_card hSub).trans hW.1
    omega
  obtain ⟨v, hvS, hvM⟩ := hExists
  obtain ⟨hvH, hvBare⟩ := mem_filter.mp hvS
  have hv7 := (mem_filter.mp hvM).2
  let A := bareRow G v
  have hA : G.IsIndepSet A := bare_row_independent v
  have hOld (x : Fin 67) (hx : x ∈ A) : Bare G v x := (mem_filter.mp hx).2
  have hpA : p ∈ A := mem_filter.mpr ⟨mem_univ p, bare_reverse hvBare⟩
  have hAH : A ∩ H = {p} := by
    ext x
    rw [mem_singleton]
    constructor
    · intro hx
      exact high_bare_neighbor_unique hSeven hvH hv7 (mem_inter.mp hx).2 hp
        (hOld x (mem_inter.mp hx).1) (bare_reverse hvBare)
    · intro he
      subst x
      exact mem_inter.mpr ⟨hpA, hp⟩
  have hA8 : A.card = 8 := by
    have hSplit := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
    change (A ∩ H).card + spokes G H v = bareDegree G v at hSplit
    rw [hAH, card_singleton] at hSplit
    change bareDegree G v = 8
    omega
  have hKeep {D J : Finset (Fin 67)} (hDA : D ⊆ A) (hDJ : D ⊆ J) : D.card ≤ bareContacts G J v :=
    card_le_card (show D ⊆ J.filter (Bare G v) from fun x hx => mem_filter.mpr ⟨hDJ hx, hOld x (hDA hx)⟩)
  have hDom (x : Fin 67) (hx : x ∉ A) : ∃ a ∈ A, G.Adj x a := by
    by_contra! hMiss
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hMiss
    have hJ9 : J.card = 9 := by change (insert x A).card = 9; rw [card_insert_of_notMem hx, hA8]
    have hSub : J ∩ H ⊆ insert x (A ∩ H) := by
      intro w hw
      obtain ⟨hwJ, hwH⟩ := mem_inter.mp hw
      exact (mem_insert.mp hwJ).elim (fun h => mem_insert.mpr (Or.inl h))
        (fun h => mem_insert_of_mem (mem_inter.mpr ⟨h, hwH⟩))
    have hWidth := (card_le_card hSub).trans (card_insert_le _ _)
    rw [hAH, card_singleton] at hWidth
    have hRet := hKeep (D := A) (J := J) Subset.rfl (fun _ h => mem_insert_of_mem h)
    exact c.star_no_nine_retaining_seven hAlpha hSpokes hSeven hp hp11 hW (J := J) (v := v) hJ hJ9 (by omega) (by omega)
  have hClique (a : Fin 67) (ha : a ∈ A) (x y : Fin 67) (hx : OrdinaryPrivateAt G A a x)
      (hy : OrdinaryPrivateAt G A a y) (hxW : x ∉ W) (hyW : y ∉ W) (hne : x ≠ y) : G.Adj x y := by
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := AtMostFiveHigh.swap_two hA ha hx hy hne hMiss
    have hJ9 : J.card = 9 := hSize.trans (by omega)
    have hRet : (A.erase a).card ≤ bareContacts G J v := hKeep (erase_subset _ _)
      (fun _ h => mem_insert_of_mem (mem_insert_of_mem h))
    rw [card_erase_of_mem ha, hA8] at hRet
    have hWidth : (J ∩ H).card ≤ 2 := by
      by_cases hap : a = p
      · have hSub : J ∩ H ⊆ {x, y} := by
          intro w hw
          obtain ⟨hwJ, hwH⟩ := mem_inter.mp hw
          rcases mem_insert.mp hwJ with hwx | hwJ
          · exact mem_insert.mpr (Or.inl hwx)
          rcases mem_insert.mp hwJ with hwy | hwOld
          · exact mem_insert_of_mem (mem_singleton.mpr hwy)
          have hwp : w ∈ ({p} : Finset (Fin 67)) := hAH ▸ mem_inter.mpr ⟨mem_of_mem_erase hwOld, hwH⟩
          exact (ne_of_mem_erase hwOld ((mem_singleton.mp hwp).trans hap.symm)).elim
        calc
          _ ≤ ({x, y} : Finset (Fin 67)).card := card_le_card hSub
          _ ≤ ({y} : Finset (Fin 67)).card + 1 := card_insert_le _ _
          _ = 2 := by simp
      · have hLow (w : Fin 67) (hw : OrdinaryPrivateAt G A a w) (hwW : w ∉ W) : w ∉ H := by
          intro hwH
          have hwP : w ≠ p := fun h => hw.1 (h.symm ▸ hpA)
          have hwS : w ∈ S := by
            by_contra hNo
            exact hwW (mem_sdiff.mpr ⟨hwH, fun h => (mem_insert.mp h).elim hwP hNo⟩)
          exact hw.2.2 p hpA (fun h => hap h.symm) (mem_filter.mp hwS).2.1.symm
        have hSub : J ∩ H ⊆ A ∩ H := by
          intro w hw
          obtain ⟨hwJ, hwH⟩ := mem_inter.mp hw
          rcases mem_insert.mp hwJ with h | hwJ
          · exact (hLow x hx hxW (h ▸ hwH)).elim
          rcases mem_insert.mp hwJ with h | hwJ
          · exact (hLow y hy hyW (h ▸ hwH)).elim
          exact mem_inter.mpr ⟨mem_of_mem_erase hwJ, hwH⟩
        have hCard := card_le_card hSub
        rw [hAH, card_singleton] at hCard
        omega
    exact c.star_no_nine_retaining_seven hAlpha hSpokes hSeven hp hp11 hW (v := v) hJ hJ9 hWidth (by omega)
  have hvA : v ∉ A := fun h => G.irrefl (hOld v h).1
  have hCount := dominating_eight_private_holders hA8 hA hvA hDom (fun x hx => (hOld x hx).1)
    (fun x _ => c.degree_le_thirteen x)
  have hCap := ordinary_private_count_with_exception_set (W := W) c.many.fourFree hClique
  have := hW.1
  omega

#print axioms Context.no_eight_grade_le_ten

end Erdos151.Order67.TwelveHighUpper
