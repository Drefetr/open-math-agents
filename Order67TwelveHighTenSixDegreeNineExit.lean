import Order67TwelveHighTenSixBudget
import Order67ElevenHighTenRetainedDegree
import Order67TwelveHighTenSevenSoleMate
import Order67TwelveHighTenFiveComplete
import Order67AtMostFiveHighCommon
import Order67EightHighNineGrades
import Order67PrivateGroups

/-! Bare degree nine at ordinary independence ten with twelve highs. -/

/- Retention at the bare neighborhood of a six-spoke grade-nine high. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective low_bare_contacts_after_enlargement
  retained_center_contact ten_centered_bare_sum_lower tenExtraNeighbors ten_bare_row_with_extras
  ten_bare_union_low_extras_width ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs)
open ManyHigh (bareRow bare_row_cut markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.six_nine_rotation (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 6) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryEnlargementStep G (bareRow G u) I ∧
      I.card = 10 ∧ (I ∩ H).card = 5 ∧ (bareRow G u ∩ H) ⊆ I ∩ H ∧
      (∀ v ∈ I ∩ H, 8 ≤ bareDegree G v ∧ 5 ≤ spokes G H v) ∧
      spokeDeficit G H I 6 + markedShortage G H I u ≤ 1 := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB9 : B.card = 9 := hb
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have huB : u ∉ B := fun h => G.irrefl (hOld u h).1
  have hB3 : (B ∩ H).card = 3 := by
    have hCut : (B ∩ H).card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
    omega
  have hLB6 : (B \ H).card = 6 := by
    have hPart := card_sdiff_add_card_inter B H
    omega
  have hLowB : bareContacts G (B \ H) u = 6 := by
    change ((B \ H).filter (Bare G u)).card = 6
    rw [filter_eq_self.mpr (fun v hv => hOld v (mem_sdiff.mp hv).1), hLB6]
  have hNoLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 52 ≤ effective G B := effective_floor_at_local_nine c.many.fourFree c.many.no14 hB hLocal hB9
    have hRaw := bareDegree_sum_eq_effective_add_excess hB
    change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hRaw
    have hCap := independent_bare_sum_high_low_cap (I := B) (r := 9) c.many.lowGrade
      (fun v hv => hGrade v (mem_inter.mp hv).2)
    have hBContacts : bareContacts G B u = 9 := by
      change (B.filter (Bare G u)).card = 9
      rw [filter_eq_self.mpr hOld, hB9]
    have hCenter := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNoLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hB9]
  have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
  obtain ⟨huI, hKeep⟩ := retained_center_contact hOld hI hChain (show 1 < B.card by omega)
  have hGrow := enlargement_chain_high_count (H := H) hChain
  have hRawLower := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten
    hI hI10 huI (show 8 ≤ bareContacts G I u by omega)
  have hRawUpper := independent_bare_sum_high_low_cap (I := I) (r := 9) c.many.lowGrade
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hWidth : (I ∩ H).card = 5 := by omega
  have hLost : ((B ∩ H) \ I).card = 0 := by omega
  have hSub : B ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  have hMark := c.marked_ten_budget hSpokes (by decide) hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩)
  have hLow := low_bare_contacts_after_enlargement (H := H) u hStep
  have hBudget : spokeDeficit G H I 6 + markedShortage G H I u ≤ 1 := by omega
  refine ⟨I, hI, hStep, hI10, hWidth, fun v hv => mem_inter.mpr ⟨hSub hv, (mem_inter.mp hv).2⟩, ?_, hBudget⟩
  intro v hv
  have hLocalDef := single_le_sum (s := I ∩ H) (f := fun x => 6 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hv
  change 6 - spokes G H v ≤ spokeDeficit G H I 6 at hLocalDef
  have hGradeSum := c.many.raw_partition_bound I
  have hOther := sum_le_sum (s := (I ∩ H).erase v) (g := fun _ => 9)
    (fun x hx => hGrade x (mem_inter.mp (mem_of_mem_erase hx)).2)
  rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hWidth] at hOther
  have hSum := sum_erase_add (I ∩ H) (bareDegree G) hv
  exact ⟨by omega, by omega⟩

open Classical in
theorem Context.six_grade_nine_five_nonbare_profile (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u x : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 5)
    (hx : G.Adj u x) (hxExtra : ¬ Bare G u x) :
    x ∈ H ∧ bareDegree G x = 9 ∧ spokes G H x = 5 ∧
      ∀ v ∈ H, Bare G u v → bareDegree G v = 9 ∧ spokes G H v = 6 := by
  let B := bareRow G u
  let I := B ∪ {x}
  have hOne : G.IsIndepSet ({x} : Finset (Fin 67)) := by simp
  have hX : ({x} : Finset (Fin 67)) ⊆ tenExtraNeighbors G u :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hx, fun h => hxExtra (mem_filter.mp h).2⟩)
  obtain ⟨hI, hSize, huI, hLow, hKeep, _⟩ := ten_bare_row_with_extras (H := H) u hX hOne
  change G.IsIndepSet I at hI
  change I.card = bareDegree G u + ({x} : Finset (Fin 67)).card at hSize
  have hI10 : I.card = 10 := by simp only [card_singleton, hb] at hSize; exact hSize
  have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten hI hI10 huI
    (show 9 ≤ bareContacts G I u by change bareContacts G I u = bareDegree G u at hKeep; omega)
  have hRawCap := independent_bare_sum_high_low_cap (I := I) (r := 9) c.many.lowGrade
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hWidthLower : 5 ≤ (I ∩ H).card := by omega
  have hCut : (B ∩ H).card + spokes G H u = bareDegree G u :=
    (bare_row_cut (G := G) (H := H) u).1
  have hInter : I ∩ H = (B ∩ H) ∪ (({x} : Finset (Fin 67)) ∩ H) :=
    union_inter_distrib_right _ _ _
  have hWidthUpper := card_union_le (B ∩ H) (({x} : Finset (Fin 67)) ∩ H)
  rw [← hInter] at hWidthUpper
  have hOneWidth : (({x} : Finset (Fin 67)) ∩ H).card ≤ 1 := by
    simpa using card_le_card (show ({x} : Finset (Fin 67)) ∩ H ⊆ {x} from inter_subset_left)
  have hMark := c.marked_ten_budget hSpokes (by decide) hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩)
  change bareContacts G (I \ H) u = spokes G H u at hLow
  have hWidth : (I ∩ H).card = 5 := by omega
  have hxH : x ∈ H := by
    by_contra hNot
    have hL : ({x} : Finset (Fin 67)) ⊆ lows H := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ x, hNot⟩)
    have hW := ten_bare_union_low_extras_width (G := G) (H := H) u hL
    have hHighCut := bare_row_cut (G := G) (H := H) u
    change (I ∩ H).card = bareContacts G H u at hW
    omega
  have hxI : x ∈ I ∩ H := mem_inter.mpr ⟨mem_union_right _ (mem_singleton_self _), hxH⟩
  have hb9 (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v = 9 := by
    have hGradeSum := c.many.raw_partition_bound I
    have hOther := sum_le_sum (s := (I ∩ H).erase v) (g := fun _ => 9)
      (fun z hz => hGrade z (mem_inter.mp (mem_of_mem_erase hz)).2)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hWidth] at hOther
    have hSum := sum_erase_add (I ∩ H) (bareDegree G) hv
    have hbCap := hGrade v (mem_inter.mp hv).2
    omega
  have hx9 := hb9 x hxI
  have hxNoSix : spokes G H x ≠ 6 := by
    intro hSix
    have hxu := ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs
      c.many.fourFree c.many.no14 c.ten c.many.lowGrade c.twelve hxH hx9 hSix hx.symm
    exact hxExtra ⟨hx, fun ⟨w, hwu, hwx⟩ => hxu.2 ⟨w, hwx, hwu⟩⟩
  have hxDef := single_le_sum (s := I ∩ H) (f := fun v => 6 - spokes G H v)
    (fun _ _ => Nat.zero_le _) hxI
  change 6 - spokes G H x ≤ spokeDeficit G H I 6 at hxDef
  have hx5 : spokes G H x = 5 := by have := hSpokes x hxH; omega
  refine ⟨hxH, hx9, hx5, ?_⟩
  intro v hv huv
  have hvI : v ∈ I ∩ H := mem_inter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨mem_univ v, huv⟩), hv⟩
  have hvNe : v ≠ x := fun h => hxExtra (h ▸ huv)
  have hvRest : v ∈ (I ∩ H).erase x := mem_erase.mpr ⟨hvNe, hvI⟩
  have hLoss := sum_erase_add (I ∩ H) (fun v => 6 - spokes G H v) hxI
  change _ + (6 - spokes G H x) = spokeDeficit G H I 6 at hLoss
  have hTerm := single_le_sum (s := (I ∩ H).erase x) (f := fun v => 6 - spokes G H v)
    (fun _ _ => Nat.zero_le _) hvRest
  exact ⟨hb9 v hvI, by have := hSpokes v hv; omega⟩

#print axioms Context.six_nine_rotation
#print axioms Context.six_grade_nine_five_nonbare_profile

end Erdos151.Order67.TwelveHighTen

/- Purity when the bare-degree-nine vertex has five or six spokes. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_grade_spoke_split tenExtraNeighbors ten_extra_neighbor_partition
  ten_bare_row_with_extras ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs ten_centered_bare_sum_lower)
open ManyHigh (bareRow)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_symm {u v : Fin 67} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨x, hxv, hxu⟩ => h.2 ⟨x, hxu, hxv⟩⟩

open Classical in
theorem Context.six_grade_nine_five_pure (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u x : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 5)
    (hx : G.Adj u x) : Bare G u x := by
  by_contra hxExtra
  have hTriple : ∃ y, G.Adj y u ∧ G.Adj y x := by
    by_contra hNo
    exact hxExtra ⟨hx, hNo⟩
  obtain ⟨y, hyu, hyx⟩ := hTriple
  have hxU : x ≠ u := hx.ne.symm
  have hyU : y ≠ u := hyu.ne
  have hyX : y ≠ x := hyx.ne
  have hyExtra : ¬Bare G u y := fun h => h.2 ⟨x, hx.symm, hyx.symm⟩
  have hxReverse : ¬Bare G x u := fun h => hxExtra (bare_symm h)
  have hyReverse : ¬Bare G y u := fun h => hyExtra (bare_symm h)
  obtain ⟨hxH, hx9, hx5, huN⟩ := c.six_grade_nine_five_nonbare_profile hSpokes hGrade hu hb hs hx hxExtra
  obtain ⟨hyH, hy9, hy5, _⟩ := c.six_grade_nine_five_nonbare_profile hSpokes hGrade hu hb hs hyu.symm hyExtra
  have hxN := (c.six_grade_nine_five_nonbare_profile hSpokes hGrade hxH hx9 hx5 hx.symm hxReverse).2.2.2
  have hyN := (c.six_grade_nine_five_nonbare_profile hSpokes hGrade hyH hy9 hy5 hyu hyReverse).2.2.2
  let T : Finset (Fin 67) := {u, x, y}
  let N (v : Fin 67) := H.filter (Bare G v)
  have hT3 : T.card = 3 := by simp [T, hxU.symm, hyU.symm, hyX.symm]
  have hT (v : Fin 67) (hv : v ∈ T) :
      v ∈ H ∧ bareDegree G v = 9 ∧ spokes G H v = 5 ∧
        ∀ w ∈ N v, bareDegree G w = 9 ∧ spokes G H w = 6 := by
    simp only [T, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨hu, hb, hs, fun w hw => huN w (mem_filter.mp hw).1 (mem_filter.mp hw).2⟩
    · exact ⟨hxH, hx9, hx5, fun w hw => hxN w (mem_filter.mp hw).1 (mem_filter.mp hw).2⟩
    · exact ⟨hyH, hy9, hy5, fun w hw => hyN w (mem_filter.mp hw).1 (mem_filter.mp hw).2⟩
  have hFour (v : Fin 67) (hv : v ∈ T) : (N v).card = 4 := by
    obtain ⟨_, h9, h5, _⟩ := hT v hv
    have hCut := bare_grade_spoke_split (G := G) (H := H) v
    change bareDegree G v = spokes G H v + (N v).card at hCut
    omega
  have hDisjoint (v : Fin 67) (hv : v ∈ T) (w : Fin 67) (hw : w ∈ T) (hne : v ≠ w) :
      Disjoint (N v) (N w) := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨hGradeA, hSpokeA⟩ := (hT v hv).2.2.2 a ha
    obtain ⟨I, _, _, _, _, hRetain, _, hBudget⟩ := c.six_nine_rotation hSpokes hGrade
      (mem_filter.mp ha).1 hGradeA hSpokeA
    have hvI : v ∈ I ∩ H :=
      hRetain (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, bare_symm (mem_filter.mp ha).2⟩, (hT v hv).1⟩)
    have hwI : w ∈ I ∩ H :=
      hRetain (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ w, bare_symm (mem_filter.mp ha').2⟩, (hT w hw).1⟩)
    have hSub : ({v, w} : Finset (Fin 67)) ⊆ I ∩ H :=
      insert_subset hvI (singleton_subset_iff.mpr hwI)
    have hLower := sum_le_sum_of_subset_of_nonneg (f := fun z => 6 - spokes G H z)
      hSub (fun _ _ _ => Nat.zero_le _)
    change _ ≤ spokeDeficit G H I 6 at hLower
    simp [hne, (hT v hv).2.2.1, (hT w hw).2.2.1] at hLower
    omega
  have hExclude : T.biUnion N ⊆ H \ T := by
    intro v hv
    obtain ⟨w, hw, hvN⟩ := mem_biUnion.mp hv
    have h6 := ((hT w hw).2.2.2 v hvN).2
    exact mem_sdiff.mpr ⟨(mem_filter.mp hvN).1, fun hvT => by
      have h5 := (hT v hvT).2.2.1
      omega⟩
  have hSum := card_le_card hExclude
  have hRest := card_sdiff_of_subset (show T ⊆ H from fun v hv => (hT v hv).1)
  rw [card_biUnion hDisjoint, sum_congr rfl hFour, sum_const, smul_eq_mul, hT3, hRest, c.twelve, hT3] at hSum
  omega

open Classical in
theorem Context.six_grade_eight_spokes_ge_five_degree_le_ten (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8) (hs : 5 ≤ spokes G H u) :
    G.degree u ≤ 10 := by
  have hExtras : (tenExtraNeighbors G u).card ≤ 2 := by
    apply extras_card_le_two_of_no_pair c.many.fourFree (Subset.rfl)
    intro T hT hInd
    by_contra! hLarge
    obtain ⟨X, hXT, hX2⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
    let I := bareRow G u ∪ X
    obtain ⟨hI, hSize, huI, hLow, hKeep, _⟩ := ten_bare_row_with_extras (H := H) u
      (hXT.trans hT) (hInd.mono (coe_subset.mpr hXT))
    change G.IsIndepSet I at hI
    change I.card = bareDegree G u + X.card at hSize
    change bareContacts G I u = bareDegree G u at hKeep
    have hI10 : I.card = 10 := by omega
    have hPart := card_sdiff_add_card_inter I H
    have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten
      hI hI10 huI (show 8 ≤ bareContacts G I u by omega)
    have hRawCap := independent_bare_sum_high_low_cap (I := I) (r := 9) c.many.lowGrade
      (fun v hv => hGrade v (mem_inter.mp hv).2)
    have hBHigh := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    have hUnion : I ∩ H = (bareRow G u ∩ H) ∪ (X ∩ H) := union_inter_distrib_right _ _ _
    have hUpper := card_union_le (bareRow G u ∩ H) (X ∩ H)
    rw [← hUnion] at hUpper
    have hMaxX := card_le_card (show X ∩ H ⊆ X from inter_subset_left)
    have hWidth : (I ∩ H).card = 5 := by omega
    have hXH : X ⊆ I ∩ H := by
      -- Achieving width five forces both extra neighbors to be high.
      have hEq : X ∩ H = X := eq_of_subset_of_card_le inter_subset_left (by omega)
      intro v hv
      rw [hUnion]
      exact mem_union_right _ (hEq.symm ▸ hv)
    have hMark := c.marked_ten_budget hSpokes (by decide) hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩)
    change bareContacts G (I \ H) u = spokes G H u at hLow
    have hGradesX (v : Fin 67) (hv : v ∈ X) : bareDegree G v ≤ 8 := by
      have hvI := hXH hv
      have hvH := (mem_inter.mp hvI).2
      have hCap := hGrade v hvH
      by_contra! hB9
      have hv9 : bareDegree G v = 9 := by omega
      have hvDef := single_le_sum (s := I ∩ H) (f := fun z => 6 - spokes G H z)
        (fun _ _ => Nat.zero_le _) hvI
      change 6 - spokes G H v ≤ spokeDeficit G H I 6 at hvDef
      have hvOrd := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hT (hXT hv))).1
      have hvNot : ¬ Bare G u v := fun h =>
        (mem_sdiff.mp (hT (hXT hv))).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hSpokeV : spokes G H v = 5 ∨ spokes G H v = 6 := by
        have := hSpokes v hvH
        omega
      exact hvNot (bare_symm (hSpokeV.elim
        (fun h5 => c.six_grade_nine_five_pure hSpokes hGrade hvH hv9 h5 hvOrd.symm)
        (fun h6 => ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs c.many.fourFree c.many.no14
          c.ten c.many.lowGrade c.twelve hvH hv9 h6 hvOrd.symm)))
    have hHighX := sum_le_sum hGradesX
    rw [sum_const, smul_eq_mul, hX2] at hHighX
    have hOther := sum_le_sum (s := (I ∩ H) \ X) (g := fun _ => 9)
      (fun v hv => hGrade v (mem_inter.mp (mem_sdiff.mp hv).1).2)
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset hXH, hWidth, hX2] at hOther
    have hTogether := sum_sdiff (f := bareDegree G) hXH
    have hRawHigh := c.many.raw_partition_bound I
    omega
  have hDegree := ten_extra_neighbor_partition (G := G) u
  omega

#print axioms Context.six_grade_nine_five_pure
#print axioms Context.six_grade_eight_spokes_ge_five_degree_le_ten

end Erdos151.Order67.TwelveHighTen

/- Additional purity consequences when the six-spoke grade-nine type is absent. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split tenExtraNeighbors ten_bare_row_with_extras
  low_bare_contacts_after_enlargement ten_centered_bare_sum_lower
  ten_six_spoke_grade_eight_low_neighbors_bare_of_grade_le_nine)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.six_no_nine_six_eight_pure (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u x : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8) (hs : spokes G H u = 6)
    (hx : G.Adj u x) : Bare G u x := by
  by_contra hExtra
  have hxH : x ∈ H := by
    by_contra hLow
    exact hExtra (ten_six_spoke_grade_eight_low_neighbors_bare_of_grade_le_nine
      c.many.fourFree c.many.no14 c.ten c.many.lowGrade hGrade hb hs hLow hx)
  let B := bareRow G u
  let I := B ∪ {x}
  have hX : ({x} : Finset (Fin 67)) ⊆ tenExtraNeighbors G u :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hx, fun h => hExtra (mem_filter.mp h).2⟩)
  obtain ⟨hI, hSize, huI, hLow, hContacts, _⟩ := ten_bare_row_with_extras (H := H) u hX (by simp)
  change G.IsIndepSet I at hI
  change I.card = bareDegree G u + ({x} : Finset (Fin 67)).card at hSize
  rw [card_singleton, hb] at hSize
  change bareContacts G (I \ H) u = spokes G H u at hLow
  change bareContacts G I u = bareDegree G u at hContacts
  have hCut : (B ∩ H).card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
  have hWidth : (I ∩ H).card ≤ 3 := by
    have hInter : I ∩ H = (B ∩ H) ∪ (({x} : Finset (Fin 67)) ∩ H) := union_inter_distrib_right _ _ _
    have hT := card_le_card (show ({x} : Finset (Fin 67)) ∩ H ⊆ {x} from inter_subset_left)
    rw [card_singleton] at hT
    have hW := card_union_le (B ∩ H) (({x} : Finset (Fin 67)) ∩ H)
    rw [← hInter] at hW
    omega
  have hNoLocal : ¬OrdinaryLocal G I := by
    intro hLocal
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hSize
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
    have hCenter := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hCap := independent_bare_sum_high_low_cap (I := I) (r := 9) c.many.lowGrade
      (fun v hv => hGrade v (mem_inter.mp hv).2)
    have hPart := card_sdiff_add_card_inter I H
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNoLocal
  have hJ10 : J.card = 10 := by rw [hStep.size, hSize]
  have hLowKeep := low_bare_contacts_after_enlargement (H := H) u hStep
  have hFullKeep : bareContacts G I u - 1 ≤ bareContacts G J u := by
    simpa using low_bare_contacts_after_enlargement (H := ∅) u hStep
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (show 0 < bareContacts G (J \ H) u by omega)
  have hW := ElevenHighThirteen.step_high_bound (H := H) hStep
  have hMark := c.marked_ten_budget hSpokes (by decide) hJ hJ10 (mem_sdiff.mpr ⟨hu, huJ⟩)
  have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten
    hJ hJ10 huJ (show 7 ≤ bareContacts G J u by omega)
  have hCap := c.many.raw_partition_bound J
  have hPart := card_sdiff_add_card_inter J H
  have hRows (v : Fin 67) (hv : v ∈ J ∩ H) : bareDegree G v ≤ 8 + (6 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hB := hGrade v hvH
    have hS := hSpokes v hvH
    by_cases h9 : bareDegree G v = 9
    · have := hNoSix v hvH h9
      omega
    · omega
  have hSum := sum_le_sum hRows
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  change _ ≤ (J ∩ H).card * 8 + spokeDeficit G H J 6 at hSum
  omega

open Classical in
theorem Context.six_no_nine_six_nine_four_pure (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u x : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 4)
    (hx : G.Adj u x) : Bare G u x := by
  by_contra hExtra
  let B := bareRow G u
  let I := B ∪ {x}
  have hX : ({x} : Finset (Fin 67)) ⊆ tenExtraNeighbors G u :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hx, fun h => hExtra (mem_filter.mp h).2⟩)
  obtain ⟨hI, hSize, huI, hLow, hContacts, _⟩ := ten_bare_row_with_extras (H := H) u hX (by simp)
  change G.IsIndepSet I at hI
  change I.card = bareDegree G u + ({x} : Finset (Fin 67)).card at hSize
  rw [card_singleton, hb] at hSize
  change bareContacts G (I \ H) u = spokes G H u at hLow
  change bareContacts G I u = bareDegree G u at hContacts
  have hCut : (B ∩ H).card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
  have hFive : 5 ≤ (I ∩ H).card := by
    have hIncl : B ∩ H ⊆ I ∩ H := fun v hv => mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
    have := card_le_card hIncl
    omega
  have hInter : I ∩ H = (B ∩ H) ∪ (({x} : Finset (Fin 67)) ∩ H) := union_inter_distrib_right _ _ _
  have hUpper := card_union_le (B ∩ H) (({x} : Finset (Fin 67)) ∩ H)
  rw [← hInter] at hUpper
  have hOne : (({x} : Finset (Fin 67)) ∩ H).card ≤ 1 := by
    simpa using card_le_card (show ({x} : Finset (Fin 67)) ∩ H ⊆ {x} from inter_subset_left)
  have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten
    hI hSize huI (show 9 ≤ bareContacts G I u by omega)
  have hMark := c.marked_ten_budget hSpokes (by decide) hI hSize (mem_sdiff.mpr ⟨hu, huI⟩)
  have hPart := card_sdiff_add_card_inter I H
  have hRawSplit := c.many.raw_partition_bound I
  have hRows (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 8 + (6 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hB := hGrade v hvH
    have hS := hSpokes v hvH
    by_cases h9 : bareDegree G v = 9
    · have := hNoSix v hvH h9
      omega
    · omega
  have hSum := sum_le_sum hRows
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  change _ ≤ (I ∩ H).card * 8 + spokeDeficit G H I 6 at hSum
  omega

#print axioms Context.six_no_nine_six_eight_pure
#print axioms Context.six_no_nine_six_nine_four_pure

end Erdos151.Order67.TwelveHighTen

/- Ordinary private swaps at a six-spoke bare nine-neighborhood. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (swap_two)
open ElevenHighThirteen (lows spokes ten_centered_bare_sum_lower)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.six_ten_grade_nine_deficit_bound (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card = 5) (huI : u ∉ I) (hKeep : 8 ≤ bareContacts G I u) :
    (∑ v ∈ I ∩ H, (9 - bareDegree G v)) ≤ 1 := by
  have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten hI hI10 huI hKeep
  have hCut := c.many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  have hSum : (∑ v ∈ I ∩ H, (9 - bareDegree G v)) + (∑ v ∈ I ∩ H, bareDegree G v) = 45 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ I ∩ H, (9 : Nat) := sum_congr rfl fun v hv =>
        Nat.sub_add_cancel (hGrade v (mem_inter.mp hv).2)
      _ = _ := by rw [sum_const, smul_eq_mul, hWidth]
  omega

open Classical in
theorem Context.six_nine_bare_row_dominates (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9) {u : Fin 67}
    (hb : bareDegree G u = 9) (hs : spokes G H u = 6) :
    ∀ x ∉ bareRow G u, ∃ a ∈ bareRow G u, G.Adj x a := by
  let B := bareRow G u
  have hB9 : B.card = 9 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hS : (B ∩ H).card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
  intro x hx
  by_contra! hMiss
  let I := insert x B
  have hI : G.IsIndepSet I := indep_insert_of_misses hB hMiss
  have hI10 : I.card = 10 := by change (insert x B).card = 10; rw [card_insert_of_notMem hx, hB9]
  have hSub : I ∩ H ⊆ insert x (B ∩ H) := by
    intro v hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvI with rfl | hvI
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hvI, hvH⟩)
  have hWidth := (card_le_card hSub).trans (card_insert_le x (B ∩ H))
  have hKeep : B.card ≤ bareContacts G I u := card_le_card (fun v hv =>
    mem_filter.mpr ⟨mem_insert_of_mem hv, (mem_filter.mp hv).2⟩)
  have hPos : 0 < bareContacts G I u := by omega
  have huI : u ∉ I := by
    intro huI
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (I.filter (Bare G u)).card from hPos)
    have hBare := (mem_filter.mp hw).2
    exact hI huI (mem_filter.mp hw).1 hBare.1.ne hBare.1
  have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten hI hI10 huI
    (show 9 ≤ bareContacts G I u by omega)
  have hCap := independent_bare_sum_high_low_cap (I := I) (r := 9) c.many.lowGrade
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.six_nine_private_pair_marks (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u a x y : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 6)
    (ha : a ∈ bareRow G u) (hx : OrdinaryPrivateAt G (bareRow G u) a x)
    (hy : OrdinaryPrivateAt G (bareRow G u) a y) (hne : x ≠ y) (hMiss : ¬ G.Adj x y) :
    a ∉ H ∧ x ∈ H ∧ y ∈ H ∧
      (let I := insert x (insert y ((bareRow G u).erase a))
       ((bareRow G u) ∩ H) ⊆ I ∩ H ∧
       4 ≤ ((I ∩ H).filter fun v => bareDegree G v = 9).card ∧
       ∀ v ∈ I ∩ H, 5 ≤ spokes G H v) := by
  let B := bareRow G u
  let S := B ∩ H
  let T := S.erase a
  let I := insert x (insert y (B.erase a))
  have hB9 : B.card = 9 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hS3 : S.card = 3 := by
    have hCut : S.card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
    omega
  obtain ⟨hI, hSize⟩ := swap_two hB ha hx hy hne hMiss
  change G.IsIndepSet I at hI
  have hI10 : I.card = 10 := by
    change I.card = B.card + 1 at hSize
    omega
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hRemain : B.erase a ⊆ I := fun v hv => mem_insert_of_mem (mem_insert_of_mem hv)
  have hKeep : 8 ≤ bareContacts G I u := by
    have hCap : (B.erase a).card ≤ bareContacts G I u :=
      card_le_card (fun v hv => mem_filter.mpr ⟨hRemain hv, hOld v (mem_of_mem_erase hv)⟩)
    rw [card_erase_of_mem ha, hB9] at hCap
    omega
  have hLow : 5 ≤ bareContacts G (I \ H) u := by
    have hSub : (B \ H).erase a ⊆ (I \ H).filter (Bare G u) := fun v hv => by
      obtain ⟨hne, hvL⟩ := mem_erase.mp hv
      obtain ⟨hvB, hvH⟩ := mem_sdiff.mp hvL
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hRemain (mem_erase.mpr ⟨hne, hvB⟩), hvH⟩,
        hOld v hvB⟩
    have hNeed : ((B \ H).erase a).card ≤ bareContacts G (I \ H) u := card_le_card hSub
    have hLoss := pred_card_le_card_erase (a := a) (s := B \ H)
    have hPart : (B \ H).card + S.card = B.card := card_sdiff_add_card_inter B H
    omega
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI
    (show 0 < bareContacts G (I \ H) u by omega)
  have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten hI hI10 huI hKeep
  have hCap := independent_bare_sum_high_low_cap (I := I) (r := 9) c.many.lowGrade
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hMark := c.marked_ten_budget hSpokes (by decide) hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩)
  have hW5 : (I ∩ H).card = 5 := by
    have hIShape : I ∩ H ⊆ insert x (insert y S) := by
      intro v hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvI with rfl | hvI
      · exact mem_insert_self _ _
      rcases mem_insert.mp hvI with rfl | h
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase h, hvH⟩))
    have hUpper := (card_le_card hIShape).trans (card_insert_le x (insert y S))
    have hY := card_insert_le y S
    omega
  have hIShape : I ∩ H ⊆ insert x (insert y T) := by
    intro v hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvI with rfl | hvI
    · exact mem_insert_self _ _
    rcases mem_insert.mp hvI with rfl | hvI
    · exact mem_insert_of_mem (mem_insert_self _ _)
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
      ⟨ne_of_mem_erase hvI, mem_inter.mpr ⟨mem_of_mem_erase hvI, hvH⟩⟩))
  have hAL : a ∉ H := by
    intro haH
    have hSize : T.card = 2 := by
      change (S.erase a).card = 2
      rw [card_erase_of_mem (mem_inter.mpr ⟨ha, haH⟩ : a ∈ S), hS3]
    have hTop := (card_le_card hIShape).trans (card_insert_le x (insert y T))
    have hY := card_insert_le y T
    omega
  have hxH : x ∈ H := by
    by_contra hxH
    have hSub : I ∩ H ⊆ insert y S := by
      intro v hv
      rcases mem_insert.mp (mem_inter.mp hv).1 with h | h
      · exact (hxH (h ▸ (mem_inter.mp hv).2)).elim
      rcases mem_insert.mp h with h | h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase h, (mem_inter.mp hv).2⟩)
    have := (card_le_card hSub).trans (card_insert_le y S)
    omega
  have hyH : y ∈ H := by
    by_contra hyH
    have hSub : I ∩ H ⊆ insert x S := by
      intro v hv
      rcases mem_insert.mp (mem_inter.mp hv).1 with h | h
      · exact mem_insert.mpr (Or.inl h)
      rcases mem_insert.mp h with h | h
      · exact (hyH (h ▸ (mem_inter.mp hv).2)).elim
      · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase h, (mem_inter.mp hv).2⟩)
    have := (card_le_card hSub).trans (card_insert_le x S)
    omega
  have hGradeLoss := c.six_ten_grade_nine_deficit_bound hGrade hI hI10 hW5 huI hKeep
  have hIGrade : 4 ≤ ((I ∩ H).filter fun v => bareDegree G v = 9).card := by
    have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
        1 ≤ (if bareDegree G v = 9 then 1 else 0) + (9 - bareDegree G v) := by
      have hCap := hGrade v (mem_inter.mp hv).2
      split <;> omega
    have hSum := sum_le_sum hEach
    simp only [sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← sum_filter, hW5] at hSum
    omega
  refine ⟨hAL, hxH, hyH, ?_, hIGrade, ?_⟩
  · intro v hv
    obtain ⟨hvB, hvH⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨hRemain (mem_erase.mpr ⟨fun h => hAL (h ▸ hvH), hvB⟩), hvH⟩
  · intro v hv
    have hTerm := single_le_sum (s := I ∩ H) (f := fun z => 6 - spokes G H z)
      (fun _ _ => Nat.zero_le _) hv
    change 6 - spokes G H v ≤ spokeDeficit G H I 6 at hTerm
    omega

#print axioms Context.six_nine_private_pair_marks

end Erdos151.Order67.TwelveHighTen

/- Private fibers exclude a six-spoke high of bare degree nine. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private fiber_card_le_two four_clique_absurd oneContact sum_fiber_sizes)
open ElevenHighThirteen (lows spokes low_bare_contacts_after_enlargement
  ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.six_no_grade_nine_six_spokes (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 6) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let A := B \ H
  let O := univ \ B
  let P := S.filter fun a => bareDegree G a = 9
  let F (a : Fin 67) := fiber G B O a
  let L (a : Fin 67) := fiber G B (lows H \ B) a
  let U (a : Fin 67) := fiber G B (H \ B) a
  let Pure (v : Fin 67) := ∀ w, G.Adj v w → Bare G v w
  have hB9 : B.card = 9 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hS3 : S.card = 3 := by
    have hCut : S.card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
    omega
  have hA6 : A.card = 6 := by
    have hCut : A.card + S.card = B.card := card_sdiff_add_card_inter B H
    omega
  have hDom := c.six_nine_bare_row_dominates hGrade hb hs
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have huB : u ∉ B := fun h => G.irrefl (hOld u h).1
  have hPure (v : Fin 67) (hv : v ∈ H) (h9 : bareDegree G v = 9) (h5 : 5 ≤ spokes G H v) : Pure v := by
    have hSix := hSpokes v hv
    by_cases h : spokes G H v = 5
    · exact fun _ hx => c.six_grade_nine_five_pure hSpokes hGrade hv h9 h hx
    · have h6 : spokes G H v = 6 := by omega
      exact fun _ hx => ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs
        c.many.fourFree c.many.no14 c.ten c.many.lowGrade c.twelve hv h9 h6 hx
  obtain ⟨J, hJ, hStep, hJ10, hJ5, hRetain, hJGrades, _⟩ := c.six_nine_rotation hSpokes hGrade hu hb hs
  have hJKeep : 8 ≤ bareContacts G J u := by
    have hContact : bareContacts G B u = 9 := by
      change (B.filter (Bare G u)).card = 9
      rw [filter_eq_self.mpr hOld, hB9]
    have hLoss : bareContacts G B u - 1 ≤ bareContacts G J u := by
      simpa using low_bare_contacts_after_enlargement (H := ∅) u hStep
    omega
  have huJ : u ∉ J := by
    intro h
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (J.filter (Bare G u)).card by
      change 0 < bareContacts G J u; omega)
    have huv := (mem_filter.mp hv).2.1
    exact hJ h (mem_filter.mp hv).1 huv.ne huv
  have hDef := c.six_ten_grade_nine_deficit_bound hGrade hJ hJ10 hJ5 huJ hJKeep
  have hP2 : 2 ≤ P.card := by
    have hRetainS : S ⊆ J ∩ H := hRetain
    have hLocal := sum_le_sum_of_subset_of_nonneg (f := fun v => 9 - bareDegree G v)
      hRetainS (fun _ _ _ => Nat.zero_le _)
    have hRows (v : Fin 67) (hv : v ∈ S) :
        1 ≤ (if bareDegree G v = 9 then 1 else 0) + (9 - bareDegree G v) := by
      have hCap := hGrade v (mem_inter.mp hv).2
      split <;> omega
    have hSum := sum_le_sum hRows
    simp only [sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← sum_filter, hS3] at hSum
    change 3 ≤ P.card + (∑ v ∈ S, (9 - bareDegree G v)) at hSum
    omega
  have hPureP (v : Fin 67) (hv : v ∈ P) : Pure v :=
    hPure v (mem_inter.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2
      (hJGrades v (hRetain (mem_filter.mp hv).1)).2
  have hDegree (v : Fin 67) (hv : v ∈ B) :
      G.degree v + (if v ∈ S then 3 else 0) + (if v ∈ P then 1 else 0) ≤ 13 := by
    by_cases hvS : v ∈ S
    · have hvH := (mem_inter.mp hvS).2
      have hvG := hJGrades v (hRetain hvS)
      by_cases hv9 : bareDegree G v = 9
      · have hvP : v ∈ P := mem_filter.mpr ⟨hvS, hv9⟩
        have hEq : G.degree v = bareDegree G v := by
          rw [← G.card_neighborFinset_eq_degree]
          change (G.neighborFinset v).card = (univ.filter (Bare G v)).card
          congr 1
          ext w
          simpa using (show G.Adj v w ↔ Bare G v w from ⟨hPureP v hvP w, fun h => h.1⟩)
        simp [hvS, hvP, hv9, hEq]
      · have hvP : v ∉ P := fun h => hv9 (mem_filter.mp h).2
        have hCap := hGrade v hvH
        have hDeg := c.six_grade_eight_spokes_ge_five_degree_le_ten hSpokes hGrade hvH (by omega) hvG.2
        simp [hvS, hvP]
        omega
    · have hvP : v ∉ P := fun h => hvS (mem_filter.mp h).1
      simpa [hvS, hvP] using c.degree_le_thirteen v
  have hWeightSum := sum_le_sum hDegree
  have hFS : B.filter (· ∈ S) = S := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_inter.mp h).1)
  have hFP : B.filter (· ∈ P) = P := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_inter.mp (mem_filter.mp h).1).1)
  simp only [sum_add_distrib, ← sum_filter, hFS, hFP, sum_const, smul_eq_mul, mul_one, hB9, hS3] at hWeightSum
  have hLedger := ordinary_private_card_add_degree_sum hB hDom
  change (∑ v ∈ B, G.degree v) + (oneContact G B O).card =
    2 * (67 - B.card) + ∑ v ∈ O, ((B.filter (G.Adj v)).card - 2) at hLedger
  have hCharge := single_le_sum (s := O) (f := fun v => (B.filter (G.Adj v)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
  rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hB9] at hCharge
  have hPrivateLower : 15 + P.card ≤ (oneContact G B O).card := by omega
  have hF {a v : Fin 67} (hv : v ∈ F a) : OrdinaryPrivateAt G B a v :=
    fiber_private hv (mem_sdiff.mp (mem_filter.mp hv).1).2
  have hLP {a v : Fin 67} (hv : v ∈ L a) : OrdinaryPrivateAt G B a v :=
    fiber_private hv (mem_sdiff.mp (mem_filter.mp hv).1).2
  have hUP {a v : Fin 67} (hv : v ∈ U a) : OrdinaryPrivateAt G B a v :=
    fiber_private hv (mem_sdiff.mp (mem_filter.mp hv).1).2
  have hUH {a v : Fin 67} (hv : v ∈ U a) : v ∈ H := (mem_sdiff.mp (mem_filter.mp hv).1).1
  have hLH {a v : Fin 67} (hv : v ∈ L a) : v ∉ H := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).2
  have hSwap {a x y : Fin 67} (ha : a ∈ B) (hx : OrdinaryPrivateAt G B a x) (hy : OrdinaryPrivateAt G B a y)
      (hne : x ≠ y) (hEdge : ¬G.Adj x y) :=
    c.six_nine_private_pair_marks hSpokes hGrade hu hb hs ha hx hy hne hEdge
  have hSlotHigh (a : Fin 67) (ha : a ∈ S) : (F a).card + (if a ∈ P then 1 else 0) ≤ 2 := by
    have hClique : G.IsClique (F a : Set (Fin 67)) := by
      intro x hx y hy hne
      by_contra hMiss
      exact (hSwap (mem_inter.mp ha).1 (hF hx) (hF hy) hne hMiss).1 (mem_inter.mp ha).2
    by_cases hP : a ∈ P
    · have hOne : (F a).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        by_contra hne
        exact (hPureP a hP x (hF hx).2.1.symm).2 ⟨y, (hF hy).2.1, (hClique hx hy hne).symm⟩
      simp only [if_pos hP]
      omega
    · simpa [hP] using fiber_card_le_two c.many.fourFree hClique
  have hHighSum := sum_le_sum hSlotHigh
  have hFilter : S.filter (· ∈ P) = P := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp h).1)
  simp only [sum_add_distrib, ← sum_filter, hFilter, sum_const, smul_eq_mul, mul_one, hS3] at hHighSum
  have hPurePair (a : Fin 67) (ha : a ∈ B) {x y : Fin 67} (hx : x ∈ U a) (hy : y ∈ U a)
      (hne : x ≠ y) (hMiss : ¬G.Adj x y) :
      (Pure x ∨ Pure y) ∧ (P.card = 2 → Pure x ∧ Pure y) := by
    obtain ⟨haL, hxH, hyH, _, hFour, hFive⟩ := hSwap ha (hUP hx) (hUP hy) hne hMiss
    let I := insert x (insert y (B.erase a))
    let X := ({x, y} : Finset (Fin 67)).filter (fun v => bareDegree G v = 9)
    change 4 ≤ ((I ∩ H).filter (fun v => bareDegree G v = 9)).card at hFour
    have hSub : (I ∩ H).filter (fun v => bareDegree G v = 9) ⊆ P ∪ X := by
      intro v hv
      obtain ⟨hvI, hv9⟩ := mem_filter.mp hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hvI
      rcases mem_insert.mp hvI with rfl | hvI
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_insert_self _ _, hv9⟩)
      rcases mem_insert.mp hvI with rfl | hvI
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hv9⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨mem_of_mem_erase hvI, hvH⟩, hv9⟩)
    have hCount := (card_le_card hSub).trans (card_union_le P X)
    have hP3 := (card_le_card (filter_subset (fun v => bareDegree G v = 9) S)).trans_eq hS3
    have hPn : P.card = (S.filter fun v => bareDegree G v = 9).card := rfl
    have hFound : 0 < X.card := by omega
    have hxI : x ∈ I ∩ H := mem_inter.mpr ⟨mem_insert_self _ _, hxH⟩
    have hyI : y ∈ I ∩ H := mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hyH⟩
    have hipx : bareDegree G x = 9 → Pure x := fun h => hPure x hxH h (hFive x hxI)
    have hipy : bareDegree G y = 9 → Pure y := fun h => hPure y hyH h (hFive y hyI)
    refine ⟨?_, ?_⟩
    · obtain ⟨v, hv⟩ := card_pos.mp hFound
      have hv9 := (mem_filter.mp hv).2
      rcases mem_insert.mp (mem_filter.mp hv).1 with rfl | hv
      · exact Or.inl (hipx hv9)
      · rw [mem_singleton.mp hv] at hv9
        exact Or.inr (hipy hv9)
    · intro hTwo
      have hFull : X = {x, y} := eq_of_subset_of_card_le (filter_subset _ _) (by
        have hCard : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
        omega)
      exact ⟨hipx (mem_filter.mp (show x ∈ X by rw [hFull]; simp)).2,
        hipy (mem_filter.mp (show y ∈ X by rw [hFull]; simp)).2⟩
  have hPureMiss {a x y : Fin 67} (hx : x ∈ U a) (hy : y ∈ U a) (hp : Pure x) : ¬G.Adj x y :=
    fun h => (hp a (hUP hx).2.1).2 ⟨y, h.symm, (hUP hy).2.1⟩
  have hNoTriple (a : Fin 67) (ha : a ∈ B) :
      ∀ T ⊆ U a, G.IsIndepSet T → T.card ≤ 2 := by
    intro T hT hInd
    let I := B.erase a ∪ T
    have hI : G.IsIndepSet I := by
      intro x hx y hy hne hEdge
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hB (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne hEdge
      · exact (hUP (hT hy)).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hEdge.symm
      · exact (hUP (hT hx)).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hEdge
      · exact hInd hx hy hne hEdge
    have hD : Disjoint (B.erase a) T := Finset.disjoint_left.mpr fun v hv hvT =>
      (hUP (hT hvT)).1 (mem_of_mem_erase hv)
    have hSize : I.card = B.card - 1 + T.card := by
      change (B.erase a ∪ T).card = _
      rw [card_union_of_disjoint hD, card_erase_of_mem ha]
    have hMax := hI.card_le_indepNum.trans_eq c.ten
    omega
  have hLowClique (a : Fin 67) (ha : a ∈ B) : G.IsClique (L a : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hMiss
    exact hLH hx (hSwap ha (hLP hx) (hLP hy) hne hMiss).2.1
  have hMixed (a : Fin 67) (ha : a ∈ B) {x y : Fin 67} (hx : x ∈ U a) (hy : y ∈ L a) : G.Adj x y := by
    by_contra hMiss
    exact hLH hy (hSwap ha (hUP hx) (hLP hy) (fun h => hLH hy (h ▸ hUH hx)) hMiss).2.2.1
  have hTriangle (a : Fin 67) : G.CliqueFreeOn (U a : Set (Fin 67)) 3 := by
    intro T hSub hT
    exact c.many.fourFree _ (hT.insert (a := a) fun v hv => (hUP (hSub hv)).2.1.symm)
  have hLowSlots (a : Fin 67) (ha : a ∈ A) :
      3 * (F a).card ≤ 6 + (U a).card ∧ (P.card = 2 → (F a).card ≤ 2) := by
    have haB := (mem_sdiff.mp ha).1
    have hCut := c.five_fiber_high_low_partition B a
    change (L a).card + (U a).card = (F a).card at hCut
    have hL2 : (L a).card ≤ 2 := fiber_card_le_two c.many.fourFree (hLowClique a haB)
    by_cases hFull : (L a).card = 2
    · have hNone : (U a).card = 0 := by
        by_contra hPos
        obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
        obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < (L a).card by omega)
        exact four_clique_absurd c.many.fourFree (hLP hx).2.1.symm (hLP hy).2.1.symm
          (hLowClique a haB hx hy hne) (hUP hw).2.1 (hMixed a haB hw hx) (hMixed a haB hw hy)
      exact ⟨by omega, fun _ => by omega⟩
    by_cases hOne : (L a).card = 1
    · obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (L a).card by omega)
      have hUOne : (U a).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        by_contra hne
        have hMiss : ¬G.Adj x y := fun h => four_clique_absurd c.many.fourFree (hUP hx).2.1.symm
          (hUP hy).2.1.symm h (hLP hz).2.1 (hMixed a haB hx hz).symm (hMixed a haB hy hz).symm
        rcases (hPurePair a haB hx hy hne hMiss).1 with hp | hp
        · exact (hp a (hUP hx).2.1).2 ⟨z, (hMixed a haB hx hz).symm, (hLP hz).2.1⟩
        · exact (hp a (hUP hy).2.1).2 ⟨z, (hMixed a haB hy hz).symm, (hLP hz).2.1⟩
      exact ⟨by omega, fun _ => by omega⟩
    have hEmpty : (L a).card = 0 := by omega
    have hLargeFiber : 3 ≤ (U a).card → (∃ p ∈ U a, Pure p) ∧
        (P.card = 2 → ∃ x ∈ U a, ∃ y ∈ U a, x ≠ y ∧ Pure x ∧ Pure y) := by
      intro hLarge
      obtain ⟨x, hx, y, hy, hne, hMiss⟩ :
          ∃ x ∈ U a, ∃ y ∈ U a, x ≠ y ∧ ¬G.Adj x y := by
        by_contra! hClique
        obtain ⟨T, hTU, hT3⟩ := exists_subset_card_eq hLarge
        exact hTriangle a (coe_subset.mpr hTU) ⟨fun x hx y hy hne => hClique x (hTU hx) y (hTU hy) hne, hT3⟩
      obtain ⟨hEither, hBoth⟩ := hPurePair a haB hx hy hne hMiss
      refine ⟨?_, fun h => ⟨x, hx, y, hy, hne, (hBoth h).1, (hBoth h).2⟩⟩
      exact hEither.elim (fun h => ⟨x, hx, h⟩) (fun h => ⟨y, hy, h⟩)
    have hU3 : (U a).card ≤ 3 := by
      by_contra! hFour
      obtain ⟨p, hp, hPure⟩ := (hLargeFiber (by omega)).1
      have hRest := card_erase_of_mem hp
      obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (show 3 ≤ ((U a).erase p).card by omega)
      have hClique : G.IsClique (T : Set (Fin 67)) := by
        intro x hx y hy hne
        by_contra hMiss
        have hxU := mem_of_mem_erase (hT hx)
        have hyU := mem_of_mem_erase (hT hy)
        have hxP := ne_of_mem_erase (hT hx)
        have hyP := ne_of_mem_erase (hT hy)
        have hInd : G.IsIndepSet ({p, x, y} : Finset (Fin 67)) :=
          indep_insert_of_misses (ElevenHighThirteen.ten_extra_pair_independent hMiss) (fun v hv => by
            rcases mem_insert.mp hv with rfl | hv
            · exact hPureMiss hp hxU hPure
            · rw [mem_singleton.mp hv]
              exact hPureMiss hp hyU hPure)
        have hCap := hNoTriple a haB _ (insert_subset hp (insert_subset hxU (singleton_subset_iff.mpr hyU))) hInd
        simp [hxP.symm, hyP.symm, hne] at hCap
      exact hTriangle a (coe_subset.mpr (hT.trans (erase_subset _ _))) ⟨hClique, hT3⟩
    have hU2 (hP : P.card = 2) : (U a).card ≤ 2 := by
      by_contra! hThree
      obtain ⟨x, hx, y, hy, hne, hPX, hPY⟩ := (hLargeFiber hThree).2 hP
      have hPair : ({x, y} : Finset (Fin 67)) ⊆ U a := insert_subset hx (singleton_subset_iff.mpr hy)
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (U a \ {x, y}).card by
        rw [card_sdiff_of_subset hPair]
        have hTwo : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
        omega)
      obtain ⟨hzU, hzPair⟩ := mem_sdiff.mp hz
      have hzx : z ≠ x := fun heq => hzPair (heq ▸ mem_insert_self _ _)
      have hzy : z ≠ y := fun heq => hzPair (heq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hInd : G.IsIndepSet ({z, x, y} : Finset (Fin 67)) :=
        indep_insert_of_misses (ElevenHighThirteen.ten_extra_pair_independent (hPureMiss hx hy hPX))
          (fun v hv => by
            rcases mem_insert.mp hv with rfl | hv
            · exact fun h => hPureMiss hx hzU hPX h.symm
            · rw [mem_singleton.mp hv]
              exact fun h => hPureMiss hy hzU hPY h.symm)
      have hCap := hNoTriple a haB _ (insert_subset hzU hPair) hInd
      simp [hne, hzx, hzy] at hCap
    exact ⟨by omega, fun h => by have := hU2 h; omega⟩
  have hHolders : (oneContact G B (H \ B)).card ≤ 8 := by
    have hSub : oneContact G B (H \ B) ⊆ (H \ B).erase u := by
      intro x hx
      obtain ⟨hxH, hx1⟩ := mem_filter.mp hx
      refine mem_erase.mpr ⟨?_, hxH⟩
      intro h
      subst x
      have hAll (v : Fin 67) (hv : v ∈ B) : G.Adj u v := (hOld v hv).1
      change (B.filter (G.Adj u)).card = 1 at hx1
      rw [filter_eq_self.mpr hAll, hB9] at hx1
      omega
    have hCut := card_sdiff_add_card_inter H B
    rw [inter_comm H B, c.twelve] at hCut
    have hErase := card_erase_of_mem (mem_sdiff.mpr ⟨hu, huB⟩)
    have hCard := card_le_card hSub
    change _ + S.card = 12 at hCut
    omega
  have hUSum : (∑ a ∈ B, (U a).card) = (oneContact G B (H \ B)).card := sum_fiber_sizes G B (H \ B)
  have hUCap := sum_le_sum_of_subset_of_nonneg (f := fun a => (U a).card)
    (show A ⊆ B from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  have hFSum : (∑ a ∈ B, (F a).card) = (oneContact G B O).card := sum_fiber_sizes G B O
  have hFPart := sum_sdiff (f := fun a => (F a).card) (show S ⊆ B from inter_subset_left)
  have hDiff : B \ S = A := by
    simp [S, A]
  rw [hDiff] at hFPart
  change (∑ a ∈ A, (F a).card) + (∑ a ∈ S, (F a).card) = _ at hFPart
  by_cases hTwo : P.card = 2
  · have hSum := sum_le_sum (s := A) (fun a ha => (hLowSlots a ha).2 hTwo)
    rw [sum_const, smul_eq_mul, hA6] at hSum
    omega
  · have hSum := sum_le_sum (s := A) (fun a ha => (hLowSlots a ha).1)
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hA6] at hSum
    omega

#print axioms Context.six_no_grade_nine_six_spokes

end Erdos151.Order67.TwelveHighTen

/- Bare and ordinary counts in a retained ten-set without the six-spoke grade-nine type. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (spokes tenExtraNeighbors ten_bare_row_with_extras ten_centered_bare_sum_lower)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.six_absent_ten_weight_bounds (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hu : u ∈ H \ I) (hDef : spokeDeficit G H I 6 ≤ 2) :
    let S := I ∩ H
    let P := S.filter fun v => bareDegree G v = 9
    let Q := S.filter fun v => bareDegree G v = 8 ∧ spokes G H v = 6
    let R := S.filter fun v => bareDegree G v = 8 ∧ spokes G H v < 6
    (∑ v ∈ I, bareDegree G v) ≤ 50 + 2 * S.card + 2 * P.card + Q.card + R.card ∧
    P.card + R.card ≤ spokeDeficit G H I 6 ∧
    5 * P.card + 6 * Q.card + ((I.filter (G.Adj u)).card - 2) ≤ 36 := by
  let S := I ∩ H
  let P := S.filter fun v => bareDegree G v = 9
  let Q := S.filter fun v => bareDegree G v = 8 ∧ spokes G H v = 6
  let R := S.filter fun v => bareDegree G v = 8 ∧ spokes G H v < 6
  have hRawEach (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v ≤ 7 + (if bareDegree G v = 9 then 2 else 0) +
        (if bareDegree G v = 8 ∧ spokes G H v = 6 then 1 else 0) +
        (if bareDegree G v = 8 ∧ spokes G H v < 6 then 1 else 0) := by
    have hvH := (mem_inter.mp hv).2
    have hV := hGrade v hvH
    have hS := hSpokes v hvH
    by_cases hb9 : bareDegree G v = 9
    · simp [hb9]
    by_cases hb8 : bareDegree G v = 8
    · by_cases hS6 : spokes G H v = 6
      · simp [hb8, hb9, hS6]
      · have hSmall : spokes G H v < 6 := by omega
        simp [hb8, hb9, hS6, hSmall]
    · simp [hb9, hb8]
      omega
  have hHigh := sum_le_sum hRawEach
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hHigh
  change _ ≤ S.card * 7 + P.card * 2 + Q.card + R.card at hHigh
  have hRaw := c.many.raw_partition_bound I
  change (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + ∑ v ∈ S, bareDegree G v at hRaw
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hDefEach (v : Fin 67) (hv : v ∈ S) :
      (if bareDegree G v = 9 then 1 else 0) +
        (if bareDegree G v = 8 ∧ spokes G H v < 6 then 1 else 0) ≤ 6 - spokes G H v := by
    have hvH := (mem_inter.mp hv).2
    have hSV := hSpokes v hvH
    by_cases hb9 : bareDegree G v = 9
    · have := hNoSix v hvH hb9
      simp [hb9]
      omega
    · simp only [if_neg hb9, zero_add]
      split <;> omega
  have hDefSum := sum_le_sum hDefEach
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hDefSum
  change P.card + R.card ≤ spokeDeficit G H I 6 at hDefSum
  have hPureP (v : Fin 67) (hv : v ∈ P) : ∀ x, G.Adj v x → Bare G v x := by
    obtain ⟨hvS, hv9⟩ := mem_filter.mp hv
    have hvH := (mem_inter.mp hvS).2
    have hV := hSpokes v hvH
    have hN := hNoSix v hvH hv9
    have hCost := single_le_sum (s := S) (f := fun z => 6 - spokes G H z) (fun _ _ => Nat.zero_le _) hvS
    change 6 - spokes G H v ≤ spokeDeficit G H I 6 at hCost
    by_cases hC : spokes G H v = 5
    · exact fun _ hx => c.six_grade_nine_five_pure hSpokes hGrade hvH hv9 hC hx
    · have hFour : spokes G H v = 4 := by omega
      exact fun _ hx => c.six_no_nine_six_nine_four_pure hSpokes hGrade hNoSix hvH hv9 hFour hx
  have hPureQ (v : Fin 67) (hv : v ∈ Q) : ∀ x, G.Adj v x → Bare G v x := by
    obtain ⟨hvS, hv8, hv6⟩ := mem_filter.mp hv
    exact fun _ hx => c.six_no_nine_six_eight_pure hSpokes hGrade hNoSix (mem_inter.mp hvS).2 hv8 hv6 hx
  have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun _ hp hq => by
    have h9 := (mem_filter.mp hp).2
    have h8 := (mem_filter.mp hq).2.1
    omega
  have hPSub : P ⊆ I := (filter_subset _ _).trans inter_subset_left
  have hQSub : Q ⊆ I := (filter_subset _ _).trans inter_subset_left
  have hPure (v : Fin 67) (hv : v ∈ P ∪ Q) : ∀ x, G.Adj v x → Bare G v x :=
    (mem_union.mp hv).elim (hPureP v) (hPureQ v)
  have hLocal := ordinary_local_of_maximum_independent hI (hI10.trans c.ten.symm)
  have hPrivate := ordinary_private_budget_of_local c.many.fourFree hLocal (union_subset hPSub hQSub) hPure
  rw [card_union_of_disjoint hPQ, hI10] at hPrivate
  have hOrdEach (v : Fin 67) (_ : v ∈ I) :
      G.degree v + (if v ∈ P then 4 else 0) + (if v ∈ Q then 5 else 0) ≤ 13 := by
    by_cases hvP : v ∈ P
    · have hvQ : v ∉ Q := fun h => Finset.disjoint_left.mp hPQ hvP h
      have h9 := (mem_filter.mp hvP).2
      rw [pure_vertex_degree_eq_bare_degree (hPureP v hvP), h9, if_pos hvP, if_neg hvQ]
    · by_cases hvQ : v ∈ Q
      · have h8 := (mem_filter.mp hvQ).2.1
        rw [pure_vertex_degree_eq_bare_degree (hPureQ v hvQ), h8, if_neg hvP, if_pos hvQ]
      · simpa [hvP, hvQ] using c.degree_le_thirteen v
  have hOrdSum := sum_le_sum hOrdEach
  have hPF : I.filter (· ∈ P) = P := by ext v; exact mem_filter.trans (and_iff_right_of_imp (fun h => hPSub h))
  have hQF : I.filter (· ∈ Q) = Q := by ext v; exact mem_filter.trans (and_iff_right_of_imp (fun h => hQSub h))
  simp only [sum_add_distrib, ← sum_filter, hPF, hQF, sum_const, smul_eq_mul, hI10] at hOrdSum
  have hOrd := ordinary_private_card_add_degree_sum hI hLocal.1
  have hCenter := single_le_sum (s := univ \ I) (f := fun v => (I.filter (G.Adj v)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, (mem_sdiff.mp hu).2⟩)
  refine ⟨?_, hDefSum, ?_⟩
  · change (∑ v ∈ I, bareDegree G v) ≤ 50 + 2 * S.card + 2 * P.card + Q.card + R.card
    omega
  · change 5 * P.card + 6 * Q.card + ((I.filter (G.Adj u)).card - 2) ≤ 36
    omega

open Classical in
theorem Context.six_no_nine_six_nine_three_pure (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u x : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 3)
    (hx : G.Adj u x) : Bare G u x := by
  by_contra hExtra
  let B := bareRow G u
  let I := B ∪ {x}
  have hX : ({x} : Finset (Fin 67)) ⊆ tenExtraNeighbors G u :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hx, fun h => hExtra (mem_filter.mp h).2⟩)
  obtain ⟨hI, hSize, huI, hLow, hContacts, _⟩ := ten_bare_row_with_extras (H := H) u hX (by simp)
  change G.IsIndepSet I at hI
  change I.card = bareDegree G u + ({x} : Finset (Fin 67)).card at hSize
  rw [card_singleton, hb] at hSize
  change bareContacts G (I \ H) u = spokes G H u at hLow
  change bareContacts G I u = bareDegree G u at hContacts
  have hCut : (B ∩ H).card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
  have hIncl : B ∩ H ⊆ I ∩ H := fun v hv =>
    mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
  have hWidthLower := card_le_card hIncl
  have hInter : I ∩ H = (B ∩ H) ∪ (({x} : Finset (Fin 67)) ∩ H) := union_inter_distrib_right _ _ _
  have hOne : (({x} : Finset (Fin 67)) ∩ H).card ≤ 1 :=
    (card_le_card (show ({x} : Finset (Fin 67)) ∩ H ⊆ {x} from inter_subset_left)).trans_eq (card_singleton x)
  have hWidthUpper := card_union_le (B ∩ H) (({x} : Finset (Fin 67)) ∩ H)
  rw [← hInter] at hWidthUpper
  have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten
    hI hSize huI (show 9 ≤ bareContacts G I u by omega)
  have hMark := c.marked_ten_budget hSpokes (by decide) hI hSize (mem_sdiff.mpr ⟨hu, huI⟩)
  have hD : spokeDeficit G H I 6 ≤ 2 := by omega
  obtain ⟨hGradeBudget, hDef, hOrd⟩ :=
    c.six_absent_ten_weight_bounds hSpokes hGrade hNoSix hI hSize (mem_sdiff.mpr ⟨hu, huI⟩) hD
  have hFull : (I.filter (G.Adj u)).card = 10 := by
    rw [filter_eq_self.mpr, hSize]
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact (mem_filter.mp h).2.1
    · rw [mem_singleton.mp h]
      exact hx
  omega

#print axioms Context.six_no_nine_six_nine_three_pure

end Erdos151.Order67.TwelveHighTen

/- The ordinary low neighbors of bare degree-eight highs. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows spokes effective tenExtraNeighbors ten_bare_row_with_extras
  ten_bare_union_low_extras_width ten_extra_neighbor_partition low_bare_contacts_after_enlargement
  ten_centered_bare_sum_lower)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.six_absent_eight_five_low_bare (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u x : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8) (hs : spokes G H u = 5)
    (hxL : x ∉ H) (hx : G.Adj u x) : Bare G u x := by
  by_contra hExtra
  let B := bareRow G u
  let I := B ∪ {x}
  have hX : ({x} : Finset (Fin 67)) ⊆ tenExtraNeighbors G u :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hx, fun h => hExtra (mem_filter.mp h).2⟩)
  obtain ⟨hI, hSize, huI, hLow, hContacts, _⟩ := ten_bare_row_with_extras (H := H) u hX (by simp)
  change G.IsIndepSet I at hI
  change I.card = bareDegree G u + ({x} : Finset (Fin 67)).card at hSize
  rw [card_singleton, hb] at hSize
  change bareContacts G (I \ H) u = spokes G H u at hLow
  change bareContacts G I u = bareDegree G u at hContacts
  have hXLow : ({x} : Finset (Fin 67)) ⊆ lows H := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hxL⟩)
  have hW := ten_bare_union_low_extras_width (G := G) (H := H) u hXLow
  change (I ∩ H).card = bareContacts G H u at hW
  have hCut := bare_row_cut (G := G) (H := H) u
  have hWidth : (I ∩ H).card = 3 := by omega
  have hNoLocal : ¬OrdinaryLocal G I := by
    intro hLocal
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hSize
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
    have hCenter := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hCap := independent_bare_sum_high_low_cap (I := I) (r := 9) c.many.lowGrade
      (fun v hv => hGrade v (mem_inter.mp hv).2)
    have hPart := card_sdiff_add_card_inter I H
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNoLocal
  have hJ10 : J.card = 10 := by rw [hStep.size, hSize]
  have hLowKeep := low_bare_contacts_after_enlargement (H := H) u hStep
  have hFullKeep : bareContacts G I u - 1 ≤ bareContacts G J u := by
    simpa using low_bare_contacts_after_enlargement (H := ∅) u hStep
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (show 0 < bareContacts G (J \ H) u by omega)
  have hGrow := ElevenHighThirteen.step_high_bound (H := H) hStep
  have hMark := c.marked_ten_budget hSpokes (by decide) hJ hJ10 (mem_sdiff.mpr ⟨hu, huJ⟩)
  have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten
    hJ hJ10 huJ (show 7 ≤ bareContacts G J u by omega)
  have hCap := c.many.raw_partition_bound J
  have hPart := card_sdiff_add_card_inter J H
  have hRows (v : Fin 67) (hv : v ∈ J ∩ H) : bareDegree G v ≤ 8 + (6 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hB := hGrade v hvH
    have hS := hSpokes v hvH
    by_cases h9 : bareDegree G v = 9
    · have := hNoSix v hvH h9
      omega
    · omega
  have hSum := sum_le_sum hRows
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  change _ ≤ (J ∩ H).card * 8 + spokeDeficit G H J 6 at hSum
  omega

open Classical in
theorem Context.six_absent_eight_four_degree_le_ten (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8) (hs : spokes G H u = 4) : G.degree u ≤ 10 := by
  have hExtras : (tenExtraNeighbors G u).card ≤ 2 := by
    apply extras_card_le_two_of_no_pair c.many.fourFree (Subset.rfl)
    intro T hT hInd
    by_contra! hLarge
    obtain ⟨X, hXT, hX2⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
    let B := bareRow G u
    let I := B ∪ X
    obtain ⟨hI, hSize, huI, hLow, hKeep, _⟩ := ten_bare_row_with_extras (H := H) u
      (hXT.trans hT) (hInd.mono (coe_subset.mpr hXT))
    change G.IsIndepSet I at hI
    change I.card = bareDegree G u + X.card at hSize
    change bareContacts G (I \ H) u = spokes G H u at hLow
    change bareContacts G I u = bareDegree G u at hKeep
    have hI10 : I.card = 10 := by omega
    have hPart := card_sdiff_add_card_inter I H
    have hCut : (B ∩ H).card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
    have hInter : I ∩ H = (B ∩ H) ∪ (X ∩ H) := union_inter_distrib_right _ _ _
    have hTop := card_union_le (B ∩ H) (X ∩ H)
    rw [← hInter] at hTop
    have hTwo : (X ∩ H).card ≤ 2 := (card_le_card (show X ∩ H ⊆ X from inter_subset_left)).trans_eq hX2
    have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten
      hI hI10 huI (show 8 ≤ bareContacts G I u by omega)
    have hMark := c.marked_ten_budget hSpokes (by decide) hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩)
    have hW6 : (I ∩ H).card = 6 := by
      have hRawSplit := c.many.raw_partition_bound I
      have hRows (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 8 + (6 - spokes G H v) := by
        have hvH := (mem_inter.mp hv).2
        have hB := hGrade v hvH
        have hS := hSpokes v hvH
        by_cases h9 : bareDegree G v = 9
        · have := hNoSix v hvH h9
          omega
        · omega
      have hSum := sum_le_sum hRows
      rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
      change _ ≤ (I ∩ H).card * 8 + spokeDeficit G H I 6 at hSum
      omega
    have hDef : spokeDeficit G H I 6 ≤ 1 := by omega
    obtain ⟨hRawOrd, hDefOrd, hOrd⟩ := c.six_absent_ten_weight_bounds hSpokes hGrade hNoSix
      hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩) (by omega)
    have hFull : (I.filter (G.Adj u)).card = 10 := by
      rw [filter_eq_self.mpr, hI10]
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact (mem_filter.mp h).2.1
      · exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hT (hXT h))).1
    omega
  have hDegree := ten_extra_neighbor_partition (G := G) u
  omega

#print axioms Context.six_absent_eight_five_low_bare
#print axioms Context.six_absent_eight_four_degree_le_ten

end Erdos151.Order67.TwelveHighTen

/- Ordinary low degree bounds below bare degree ten. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split tenExtraNeighbors ten_bare_row_with_extras
  ten_bare_union_low_extras_width ten_extra_low_neighbor_partition low_bare_contacts_after_enlargement
  ten_centered_bare_sum_lower)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.six_grade_raw_cap (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 4 * (I ∩ H).card := by
  have hBound := independent_bare_sum_high_low_cap (I := I) (r := 9) c.many.lowGrade
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem Context.six_no_width_one_nine (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hWidth : (I ∩ H).card ≤ 1) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNonlocal
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
    have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
    have hJWidth := ElevenHighThirteen.step_high_bound (H := H) hStep
    have hEff := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hEff
    have hCap := c.six_grade_raw_cap hGrade J
    have hFloor := c.local_ten_floor hJ hJ10
    omega
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
  have hEff := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hEff
  have hCap := c.six_grade_raw_cap hGrade I
  omega

open Classical in
private theorem Context.six_ordinary_low_plus_high_bare_le_thirteen (c : Context G H) (u : Fin 67) :
    ordinaryContacts G (lows H) u + bareContacts G H u ≤ 13 := by
  have hOrd := ordinary_degree_high_low_partition G H u
  change ordinaryContacts G (lows H) u + ordinaryContacts G H u = G.degree u at hOrd
  have hBare : bareContacts G H u ≤ ordinaryContacts G H u :=
    card_le_card (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩)
  have hd := c.degree_le_thirteen u
  omega

open Classical in
theorem Context.six_ordinary_low_seven_ge_five (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9) {u : Fin 67}
    (hb : bareDegree G u = 7) (hs : 5 ≤ spokes G H u) :
    ordinaryContacts G (lows H) u ≤ spokes G H u + 2 := by
  let X := tenExtraNeighbors G u ∩ lows H
  have hX2 : X.card ≤ 2 := by
    apply extras_card_le_two_of_no_pair c.many.fourFree (show X ⊆ tenExtraNeighbors G u from inter_subset_left)
    intro T hT hInd
    by_contra! hLarge
    obtain ⟨Q, hQT, hQ2⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
    have hQX := hQT.trans hT
    let I := (univ.filter (Bare G u)) ∪ Q
    obtain ⟨hI, hSize, huI, _, hKeep, _⟩ := ten_bare_row_with_extras (H := H) u
      (hQX.trans inter_subset_left) (hInd.mono (coe_subset.mpr hQT))
    change G.IsIndepSet I at hI
    change I.card = bareDegree G u + Q.card at hSize
    change bareContacts G I u = bareDegree G u at hKeep
    have hI9 : I.card = 9 := by omega
    have hWidth : (I ∩ H).card = bareContacts G H u :=
      ten_bare_union_low_extras_width u (hQX.trans inter_subset_right)
    have hCut := bare_grade_spoke_split (G := G) (H := H) u
    have hLocal : OrdinaryLocal G I := by
      by_contra hNot
      obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
      have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
      have hGrow := ElevenHighThirteen.step_high_bound (H := H) hStep
      have hLoss : bareContacts G I u - 1 ≤ bareContacts G J u := by
        simpa using low_bare_contacts_after_enlargement (H := ∅) u hStep
      have huJ : u ∉ J := by
        intro huJ
        obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (J.filter (Bare G u)).card by
          change 0 < bareContacts G J u; omega)
        have huv := (mem_filter.mp hv).2.1
        exact hJ huJ (mem_filter.mp hv).1 huv.ne huv
      have hFloor := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten hJ hJ10 huJ
        (show 6 ≤ bareContacts G J u by omega)
      have hCap := c.six_grade_raw_cap hGrade J
      omega
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
    have hCap := c.six_grade_raw_cap hGrade I
    have hEff := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hEff
    have hCenter := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    omega
  have hLow : spokes G H u + X.card = ordinaryContacts G (lows H) u := ten_extra_low_neighbor_partition u
  omega

open Classical in
theorem Context.six_ordinary_low_seven_le_nine (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 7) : ordinaryContacts G (lows H) u ≤ 9 := by
  have hS := hSpokes u hu
  by_cases hLarge : 5 ≤ spokes G H u
  · have := c.six_ordinary_low_seven_ge_five hGrade hb hLarge
    omega
  by_cases hSmall : spokes G H u ≤ 2
  · have hCap := c.six_ordinary_low_plus_high_bare_le_thirteen u
    have hCut := bare_grade_spoke_split (G := G) (H := H) u
    omega
  let X := tenExtraNeighbors G u ∩ lows H
  have hX5 : X.card ≤ 5 := by
    apply triangleFree_independentTwo_card_le_five
      (extras_triangle_free c.many.fourFree (show X ⊆ tenExtraNeighbors G u from inter_subset_left))
    intro T hT hInd
    by_contra! hBigger
    obtain ⟨Q, hQT, hQ3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hQX := hQT.trans hT
    let I := (univ.filter (Bare G u)) ∪ Q
    obtain ⟨hI, hSize, huI, _, hKeep, _⟩ := ten_bare_row_with_extras (H := H) u
      (hQX.trans inter_subset_left) (hInd.mono (coe_subset.mpr hQT))
    change G.IsIndepSet I at hI
    change I.card = bareDegree G u + Q.card at hSize
    change bareContacts G I u = bareDegree G u at hKeep
    have hWidth : (I ∩ H).card = bareContacts G H u :=
      ten_bare_union_low_extras_width u (hQX.trans inter_subset_right)
    have hCut := bare_grade_spoke_split (G := G) (H := H) u
    have hI10 : I.card = 10 := by omega
    have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten hI hI10 huI
      (show 7 ≤ bareContacts G I u by omega)
    have hCap := c.six_grade_raw_cap hGrade I
    omega
  have hLow : spokes G H u + X.card = ordinaryContacts G (lows H) u := ten_extra_low_neighbor_partition u
  omega

open Classical in
theorem Context.six_ordinary_low_six_le_eleven (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 6) : ordinaryContacts G (lows H) u ≤ 11 := by
  have hS := hSpokes u hu
  have hCut := bare_grade_spoke_split (G := G) (H := H) u
  by_cases hSmall : spokes G H u ≤ 4
  · have hCap := c.six_ordinary_low_plus_high_bare_le_thirteen u
    omega
  let X := tenExtraNeighbors G u ∩ lows H
  have hX5 : X.card ≤ 5 := by
    apply triangleFree_independentTwo_card_le_five
      (extras_triangle_free c.many.fourFree (show X ⊆ tenExtraNeighbors G u from inter_subset_left))
    intro T hT hInd
    by_contra! hBigger
    obtain ⟨Q, hQT, hQ3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hQX := hQT.trans hT
    let I := (univ.filter (Bare G u)) ∪ Q
    obtain ⟨hI, hSize, _, _, _, _⟩ := ten_bare_row_with_extras (H := H) u
      (hQX.trans inter_subset_left) (hInd.mono (coe_subset.mpr hQT))
    change G.IsIndepSet I at hI
    change I.card = bareDegree G u + Q.card at hSize
    have hWidth : (I ∩ H).card = bareContacts G H u :=
      ten_bare_union_low_extras_width u (hQX.trans inter_subset_right)
    exact c.six_no_width_one_nine hGrade hI (by omega) (by omega)
  have hLow : spokes G H u + X.card = ordinaryContacts G (lows H) u := ten_extra_low_neighbor_partition u
  omega

open Classical in
theorem Context.six_absent_eight_ordinary_low_caps (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8) :
    ordinaryContacts G (lows H) u ≤ 8 ∧
      (spokes G H u ≤ 3 → ordinaryContacts G (lows H) u ≤ spokes G H u + 5) ∧
      (spokes G H u = 4 → G.degree u ≤ 10 ∧ ordinaryContacts G (lows H) u ≤ 6) ∧
      (spokes G H u = 5 → ordinaryContacts G (lows H) u = 5) ∧
      (7 ≤ ordinaryContacts G (lows H) u → spokes G H u ≤ 3) := by
  have hContact (hPure : ∀ v ∉ H, G.Adj u v → Bare G u v) :
      ordinaryContacts G (lows H) u = spokes G H u := by
    change ((lows H).filter (G.Adj u)).card = ((lows H).filter (Bare G u)).card
    congr 1
    ext v
    simp only [mem_filter]
    exact and_congr_right (fun hv => ⟨hPure v (mem_sdiff.mp hv).2, fun h => h.1⟩)
  have hFour (hS4 : spokes G H u = 4) : G.degree u ≤ 10 ∧ ordinaryContacts G (lows H) u ≤ 6 := by
    have hDegree := c.six_absent_eight_four_degree_le_ten hSpokes hGrade hNoSix hu hb hS4
    have hCut := bare_grade_spoke_split (G := G) (H := H) u
    have hOrd := ordinary_degree_high_low_partition G H u
    change ordinaryContacts G (lows H) u + ordinaryContacts G H u = G.degree u at hOrd
    have hBare : bareContacts G H u ≤ ordinaryContacts G H u :=
      card_le_card (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩)
    exact ⟨hDegree, by omega⟩
  have hFive (hS5 : spokes G H u = 5) : ordinaryContacts G (lows H) u = 5 :=
    (hContact (fun _ hv h => c.six_absent_eight_five_low_bare hSpokes hGrade hNoSix hu hb hS5 hv h)).trans hS5
  have hSix (hS6 : spokes G H u = 6) : ordinaryContacts G (lows H) u = 6 :=
    (hContact (fun _ _ h => c.six_no_nine_six_eight_pure hSpokes hGrade hNoSix hu hb hS6 h)).trans hS6
  have hSmall : ordinaryContacts G (lows H) u ≤ spokes G H u + 5 := by
    let E := tenExtraNeighbors G u ∩ lows H
    have hExtras : E.card ≤ 5 := by
      apply triangleFree_independentTwo_card_le_five
        (extras_triangle_free c.many.fourFree (show E ⊆ tenExtraNeighbors G u from inter_subset_left))
      intro T hT hInd
      obtain ⟨hI, hSize, _, _, _, _⟩ := ten_bare_row_with_extras (H := H) u
        (hT.trans inter_subset_left) hInd
      have hCap := hI.card_le_indepNum.trans_eq c.ten
      omega
    have hLow : spokes G H u + E.card = ordinaryContacts G (lows H) u := ten_extra_low_neighbor_partition u
    omega
  have hS := hSpokes u hu
  have hLargeImplies (hLarge : 7 ≤ ordinaryContacts G (lows H) u) : spokes G H u ≤ 3 := by
    by_contra! hNot
    have hCases : spokes G H u = 4 ∨ spokes G H u = 5 ∨ spokes G H u = 6 := by omega
    rcases hCases with h | h | h
    · have := (hFour h).2
      omega
    · have := hFive h
      omega
    · have := hSix h
      omega
  have hLimit : ordinaryContacts G (lows H) u ≤ 8 := by
    by_contra! hNot
    have := hLargeImplies (by omega)
    omega
  exact ⟨hLimit, fun _ => hSmall, hFour, hFive, hLargeImplies⟩

open Classical in
theorem Context.six_absent_nine_pure_of_three_or_more (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u x : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : 3 ≤ spokes G H u)
    (hx : G.Adj u x) : Bare G u x := by
  have hS := hSpokes u hu
  have hNo := hNoSix u hu hb
  have hCases : spokes G H u = 3 ∨ spokes G H u = 4 ∨ spokes G H u = 5 := by omega
  rcases hCases with h | h | h
  · exact c.six_no_nine_six_nine_three_pure hSpokes hGrade hNoSix hu hb h hx
  · exact c.six_no_nine_six_nine_four_pure hSpokes hGrade hNoSix hu hb h hx
  · exact c.six_grade_nine_five_pure hSpokes hGrade hu hb h hx

open Classical in
theorem Context.six_absent_nine_ordinary_low_le_four_add_pure (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) :
    ordinaryContacts G (lows H) u ≤ 4 + (if ∀ w, G.Adj u w → Bare G u w then 1 else 0) := by
  by_cases hPure : ∀ w, G.Adj u w → Bare G u w
  · have hLow : ordinaryContacts G (lows H) u = spokes G H u := by
      change ((lows H).filter (G.Adj u)).card = ((lows H).filter (Bare G u)).card
      congr 1
      ext v
      simp only [mem_filter]
      exact and_congr_right (fun _ => ⟨hPure v, fun h => h.1⟩)
    have hS := hSpokes u hu
    have hN := hNoSix u hu hb
    rw [if_pos hPure]
    omega
  rw [if_neg hPure, add_zero]
  have hs : spokes G H u ≤ 2 := by
    by_contra! hMany
    exact hPure (fun w h => c.six_absent_nine_pure_of_three_or_more hSpokes hGrade hNoSix hu hb hMany h)
  have hExtras : (tenExtraNeighbors G u).card ≤ 2 := by
    apply extras_card_le_two_of_no_pair c.many.fourFree (Subset.rfl)
    intro T hT hInd
    obtain ⟨hI, hSize, _, _, _, _⟩ := ten_bare_row_with_extras (H := H) u hT hInd
    have hCap := hI.card_le_indepNum.trans_eq c.ten
    omega
  have hX : ((tenExtraNeighbors G u) ∩ lows H).card ≤ (tenExtraNeighbors G u).card :=
    card_le_card inter_subset_left
  have hLow := ten_extra_low_neighbor_partition (G := G) (H := H) u
  omega

#print axioms Context.six_ordinary_low_seven_le_nine
#print axioms Context.six_ordinary_low_six_le_eleven
#print axioms Context.six_absent_eight_ordinary_low_caps
#print axioms Context.six_absent_nine_ordinary_low_le_four_add_pure

end Erdos151.Order67.TwelveHighTen

/- Saturation around a five-spoke bare degree-nine high. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts oneContact)
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split low_bare_contacts_after_enlargement
  ten_centered_bare_sum_lower)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.six_absent_raw_deficit (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 3 * (I ∩ H).card + spokeDeficit G H I 6 := by
  have hRows (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 8 + (6 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hB := hGrade v hvH
    have hS := hSpokes v hvH
    by_cases h9 : bareDegree G v = 9
    · have := hNoSix v hvH h9
      omega
    · omega
  have hHigh := sum_le_sum hRows
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  change _ ≤ (I ∩ H).card * 8 + spokeDeficit G H I 6 at hHigh
  have hCap := c.many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.six_absent_nine_five_local (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 5) :
    OrdinaryLocal G (bareRow G u) := by
  let B := bareRow G u
  have hB9 : B.card = 9 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hCut : (B ∩ H).card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
  have hPart := card_sdiff_add_card_inter B H
  have hFull : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr hOld, hB9]
  have hLow : bareContacts G (B \ H) u = 5 := by
    have hBL5 : (B \ H).card = 5 := by omega
    change ((B \ H).filter (Bare G u)).card = 5
    rw [filter_eq_self.mpr (fun v hv => hOld v (mem_sdiff.mp hv).1), hBL5]
  by_contra hNot
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNot
  have hI10 : I.card = 10 := by rw [hStep.size, hB9]
  have hKeepL := low_bare_contacts_after_enlargement (H := H) u hStep
  have hKeep : bareContacts G B u - 1 ≤ bareContacts G I u := by
    simpa using low_bare_contacts_after_enlargement (H := ∅) u hStep
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (show 0 < bareContacts G (I \ H) u by omega)
  have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten hI hI10 huI
    (show 8 ≤ bareContacts G I u by omega)
  have hCap := c.six_absent_raw_deficit hSpokes hGrade hNoSix I
  have hGrow := ElevenHighThirteen.step_high_bound (H := H) hStep
  have hMark := c.marked_ten_budget hSpokes (by decide) hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩)
  have hWidth : (I ∩ H).card = 6 := by omega
  have hDef : spokeDeficit G H I 6 ≤ 1 := by omega
  obtain ⟨hRawWeight, hDefWeight, hOrd⟩ :=
    c.six_absent_ten_weight_bounds hSpokes hGrade hNoSix hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩) (by omega)
  have hCount : bareContacts G I u ≤ (I.filter (G.Adj u)).card :=
    card_le_card (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩)
  omega

open Classical in
theorem Context.six_absent_nine_five_spoke_grades (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 5) :
    let B := bareRow G u
    let S := B ∩ H
    let M := S.filter fun v => bareDegree G v = 9
    let N := S \ M
    M.card = 2 ∧ N.card = 2 ∧
      (∀ v ∈ N, bareDegree G v = 8 ∧ spokes G H v ≤ 4 ∧ ¬(∀ w, G.Adj v w → Bare G v w)) ∧
      (∑ v ∈ univ \ B, (bareContacts G B v - 2)) = 7 := by
  let B := bareRow G u
  let S := B ∩ H
  let L := B \ H
  let M := S.filter fun v => bareDegree G v = 9
  let N := S \ M
  let P := S.filter fun v => ∀ w, G.Adj v w → Bare G v w
  let Pure (v : Fin 67) := ∀ w, G.Adj v w → Bare G v w
  have hB9 : B.card = 9 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have huB : u ∉ B := fun h => G.irrefl (hOld u h).1
  have hS4 : S.card = 4 := by
    have hCut : S.card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
    omega
  have hL5 : L.card = 5 := by
    have hPart : L.card + S.card = B.card := card_sdiff_add_card_inter B H
    omega
  have hLocal : OrdinaryLocal G B := c.six_absent_nine_five_local hSpokes hGrade hNoSix hu hb hs
  have hFloor : 52 ≤ effective G B := effective_floor_at_local_nine c.many.fourFree c.many.no14 hB hLocal hB9
  have hFull : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr hOld, hB9]
  have hEff := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hEff
  have hCenter := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
  have hRaw := c.many.raw_partition_bound B
  change _ ≤ 5 * L.card + ∑ v ∈ S, bareDegree G v at hRaw
  have hH34 : 34 ≤ ∑ v ∈ S, bareDegree G v := by omega
  have hMin (v : Fin 67) (hv : v ∈ S) : 7 ≤ bareDegree G v := by
    have hRest := sum_le_sum (s := S.erase v) (g := fun _ => 9)
      (fun w hw => hGrade w (mem_inter.mp (mem_of_mem_erase hw)).2)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hS4] at hRest
    have hAdd := sum_erase_add S (bareDegree G) hv
    omega
  have hGradeRows (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 8 + (if bareDegree G v = 9 then 1 else 0) := by
    have hTop := hGrade v (mem_inter.mp hv).2
    split <;> omega
  have hGradeSum := sum_le_sum hGradeRows
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one, hS4] at hGradeSum
  change _ ≤ 32 + M.card at hGradeSum
  have hMlo : 2 ≤ M.card := by omega
  have hPrivate := ordinary_private_budget_of_local c.many.fourFree hLocal
    ((filter_subset _ _).trans (show S ⊆ B from inter_subset_left)) (fun v hv => (mem_filter.mp hv).2)
  have hRetain : 5 ≤ (L.filter (G.Adj u)).card := by
    rw [filter_eq_self.mpr (fun v hv => (hOld v (mem_sdiff.mp hv).1).1), hL5]
  have hOrdLow := ordinary_low_contacts_lower_bound hB hLocal.1
    (fun v _ => c.degree_le_thirteen v) hu huB hRetain hPrivate
  change 134 + 15 * S.card + P.card + 5 ≤
    (∑ v ∈ S, ordinaryContacts G (lows H) v) + 17 * B.card + 2 * H.card at hOrdLow
  rw [c.twelve, hB9, hS4] at hOrdLow
  have hOrdRows (v : Fin 67) (hv : v ∈ S) :
      ordinaryContacts G (lows H) v + (if bareDegree G v = 9 then 5 else 0) ≤
        9 + (if Pure v then 1 else 0) := by
    have hvH := (mem_inter.mp hv).2
    have hV := hGrade v hvH
    have hMin := hMin v hv
    by_cases hNine : bareDegree G v = 9
    · have hBound := c.six_absent_nine_ordinary_low_le_four_add_pure hSpokes hGrade hNoSix hvH hNine
      rw [if_pos hNine]
      change ordinaryContacts G (lows H) v ≤ 4 + (if Pure v then 1 else 0) at hBound
      omega
    · rw [if_neg hNine, add_zero]
      by_cases hEight : bareDegree G v = 8
      · have hBound := (c.six_absent_eight_ordinary_low_caps hSpokes hGrade hNoSix hvH hEight).1
        omega
      · have hSeven : bareDegree G v = 7 := by omega
        have hBound := c.six_ordinary_low_seven_le_nine hSpokes hGrade hvH hSeven
        omega
  have hOrdSum := sum_le_sum hOrdRows
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one, hS4] at hOrdSum
  have hPCount : (∑ v ∈ S, if Pure v then (1 : Nat) else 0) = P.card := by simp [Pure, P]
  rw [hPCount] at hOrdSum
  change (∑ v ∈ S, ordinaryContacts G (lows H) v) + M.card * 5 ≤ 36 + P.card at hOrdSum
  have hM2 : M.card = 2 := by omega
  have hN2 : N.card = 2 := by
    change (S \ M).card = 2
    rw [card_sdiff_of_subset (show M ⊆ S from filter_subset _ _), hS4, hM2]
  have hGradeExact := (sum_eq_sum_iff_of_le hGradeRows).mp (show
      (∑ v ∈ S, bareDegree G v) = ∑ v ∈ S, (8 + (if bareDegree G v = 9 then 1 else 0)) by
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one, hS4]
    change _ = 32 + M.card
    omega)
  have hN8 (v : Fin 67) (hv : v ∈ N) : bareDegree G v = 8 := by
    have hvS := (mem_sdiff.mp hv).1
    have hN9 : bareDegree G v ≠ 9 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvS, h⟩)
    simpa [hN9] using hGradeExact v hvS
  have hMOrd (v : Fin 67) (hv : v ∈ M) :
      ordinaryContacts G (lows H) v ≤ 4 + (if Pure v then 1 else 0) :=
    c.six_absent_nine_ordinary_low_le_four_add_pure hSpokes hGrade hNoSix
      (mem_inter.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2
  have hNOrd (v : Fin 67) (hv : v ∈ N) : ordinaryContacts G (lows H) v ≤ 8 :=
    (c.six_absent_eight_ordinary_low_caps hSpokes hGrade hNoSix
      (mem_inter.mp (mem_sdiff.mp hv).1).2 (hN8 v hv)).1
  have hAtLeastSix (v : Fin 67) (hv : v ∈ N) :
      6 + (if Pure v then 1 else 0) ≤ ordinaryContacts G (lows H) v := by
    let C := fun w => ordinaryContacts G (lows H) w
    let D := fun w => if Pure w then (1 : Nat) else 0
    have hMSum := sum_le_sum hMOrd
    rw [sum_add_distrib, sum_const, smul_eq_mul, hM2] at hMSum
    change (∑ w ∈ M, C w) ≤ 8 + ∑ w ∈ M, D w at hMSum
    have hNRest := sum_le_sum (s := N.erase v) (g := fun _ => 8)
      (fun w hw => hNOrd w (mem_of_mem_erase hw))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hN2] at hNRest
    have hCsplit := sum_sdiff (f := C) (show M ⊆ S from filter_subset _ _)
    have hDsplit := sum_sdiff (f := D) (show M ⊆ S from filter_subset _ _)
    have hCerase := sum_erase_add N C hv
    have hDterm := single_le_sum (s := N) (f := D) (fun _ _ => Nat.zero_le _) hv
    have hDSum : (∑ w ∈ S, D w) = P.card := by simp [D, Pure, P, ← sum_filter]
    change (∑ w ∈ N, C w) + (∑ w ∈ M, C w) = _ at hCsplit
    change (∑ w ∈ N, D w) + (∑ w ∈ M, D w) = _ at hDsplit
    change (∑ w ∈ N.erase v, C w) ≤ 8 at hNRest
    change (∑ w ∈ N.erase v, C w) + C v = ∑ w ∈ N, C w at hCerase
    have hOrdLower : 22 + P.card ≤ ∑ w ∈ S, C w := by
      change 134 + 15 * 4 + P.card + 5 ≤ (∑ w ∈ S, C w) + 17 * 9 + 2 * 12 at hOrdLow
      omega
    change 6 + D v ≤ C v
    omega
  have hNTypes (v : Fin 67) (hv : v ∈ N) : bareDegree G v = 8 ∧ spokes G H v ≤ 4 ∧ ¬ Pure v := by
    have hvH := (mem_inter.mp (mem_sdiff.mp hv).1).2
    have hGradeV := hN8 v hv
    have hLower := hAtLeastSix v hv
    have hSp := hSpokes v hvH
    have hNotPure : ¬ Pure v := by
      intro hp
      have hContact : ordinaryContacts G (lows H) v = spokes G H v := by
        change ((lows H).filter (G.Adj v)).card = ((lows H).filter (Bare G v)).card
        congr 1
        ext w
        simp only [mem_filter]
        exact and_congr_right fun _ => ⟨hp w, fun h => h.1⟩
      rw [if_pos hp, hContact] at hLower
      omega
    have hNoSixSp : spokes G H v ≠ 6 := fun h => hNotPure
      (fun _ hx => c.six_no_nine_six_eight_pure hSpokes hGrade hNoSix hvH hGradeV h hx)
    have hNoFiveSp : spokes G H v ≠ 5 := by
      intro h
      have h5 := (c.six_absent_eight_ordinary_low_caps hSpokes hGrade hNoSix hvH hGradeV).2.2.2.1 h
      omega
    exact ⟨hGradeV, by omega, hNotPure⟩
  refine ⟨hM2, hN2, hNTypes, ?_⟩
  change (∑ v ∈ univ \ B, (bareContacts G B v - 2)) = 7
  omega

open Classical in
theorem Context.six_absent_nine_five_saturated (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 5) :
    let B := bareRow G u
    let S := B ∩ H
    let M := S.filter fun v => bareDegree G v = 9
    let N := S \ M
    M.card = 2 ∧ N.card = 2 ∧
      (∀ v ∈ M, spokes G H v = 5) ∧
      (∀ v ∈ N, bareDegree G v = 8 ∧ spokes G H v = 3) ∧
      (∀ v ∈ (H \ B).erase u, bareContacts G S v = 2) := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let M := S.filter fun v => bareDegree G v = 9
  let N := S \ M
  let Pure (v : Fin 67) := ∀ w, G.Adj v w → Bare G v w
  have hB9 : B.card = 9 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have huB : u ∉ B := fun h => G.irrefl (hOld u h).1
  have hFullB : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr hOld, hB9]
  have hS4 : S.card = 4 := by
    have hCut : S.card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
    omega
  have hW7 : W.card = 7 := by
    have hHPart := card_sdiff_add_card_inter H B
    rw [inter_comm H B, c.twelve] at hHPart
    change (H \ B).card + S.card = 12 at hHPart
    have hErase : W.card = (H \ B).card - 1 := card_erase_of_mem (mem_sdiff.mpr ⟨hu, huB⟩)
    omega
  obtain ⟨hM2, hN2, hNTypes, hExcess⟩ := c.six_absent_nine_five_spoke_grades hSpokes hGrade hNoSix hu hb hs
  change M.card = 2 at hM2
  change N.card = 2 at hN2
  change (∑ w ∈ univ \ B, (bareContacts G B w - 2)) = 7 at hExcess
  have hExcessOther : (∑ w ∈ (univ \ B).erase u, (bareContacts G B w - 2)) = 0 := by
    have hSplit := sum_erase_add (univ \ B) (fun w => bareContacts G B w - 2)
      (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
    omega
  have hWCap (w : Fin 67) (hw : w ∈ W) : bareContacts G S w ≤ 2 := by
    have hwO : w ∈ (univ \ B).erase u := mem_erase.mpr
      ⟨ne_of_mem_erase hw, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_of_mem_erase hw)).2⟩⟩
    have hTerm := single_le_sum (s := (univ \ B).erase u) (f := fun w => bareContacts G B w - 2)
      (fun _ _ => Nat.zero_le _) hwO
    have hSub : bareContacts G S w ≤ bareContacts G B w := card_le_card (filter_subset_filter _ inter_subset_left)
    omega
  have hCrossUpper := sum_le_sum hWCap
  rw [sum_const, smul_eq_mul, hW7, sum_bareContacts_comm W S] at hCrossUpper
  have hSplit (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v = spokes G H v + bareContacts G W v + 1 := by
    have hPart := bare_grade_spoke_split (G := G) (H := H) v
    have hRow := bare_high_contacts_around_row hB (mem_inter.mp hv).1 hu (hOld v (mem_inter.mp hv).1)
    change bareContacts G H v = bareContacts G W v + 1 at hRow
    omega
  have hBase (v : Fin 67) (hv : v ∈ S) : 3 ≤ bareContacts G W v := by
    have hV := hSplit v hv
    by_cases hvM : v ∈ M
    · have h9 := (mem_filter.mp hvM).2
      have hBound := hSpokes v (mem_inter.mp hv).2
      have hNo := hNoSix v (mem_inter.mp hv).2 h9
      omega
    · have hN : v ∈ N := mem_sdiff.mpr ⟨hv, hvM⟩
      have hType := hNTypes v hN
      omega
  have hMPure (v : Fin 67) (hv : v ∈ M) : Pure v := by
    by_contra hImpure
    obtain ⟨hvS, hv9⟩ := mem_filter.mp hv
    have hvH := (mem_inter.mp hvS).2
    have hLow : spokes G H v ≤ 2 := by
      by_contra! hBig
      exact hImpure (fun _ hx => c.six_absent_nine_pure_of_three_or_more hSpokes hGrade hNoSix hvH hv9 hBig hx)
    have hRow := hSplit v hvS
    have hLower := sum_le_sum (s := S.erase v) (fun w hw => hBase w (mem_of_mem_erase hw))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hvS, hS4] at hLower
    have hAdd := sum_erase_add S (bareContacts G W) hvS
    omega
  have hNThree (v : Fin 67) (hv : v ∈ N) : spokes G H v ≤ 3 := by
    by_contra! hMany
    obtain ⟨hv8, hvSpokes, _⟩ := hNTypes v hv
    have hv4 : spokes G H v = 4 := by omega
    have hvS := (mem_sdiff.mp hv).1
    have hvH := (mem_inter.mp hvS).2
    have hDegree := (c.six_absent_eight_ordinary_low_caps hSpokes hGrade hNoSix hvH hv8).2.2.1 hv4
    have hLocal : OrdinaryLocal G B := c.six_absent_nine_five_local hSpokes hGrade hNoSix hu hb hs
    have hMB : M ⊆ B := (filter_subset _ _).trans inter_subset_left
    have hPrivate := ordinary_private_budget_of_local c.many.fourFree hLocal hMB hMPure
    rw [hM2, hB9] at hPrivate
    change (oneContact G B (univ \ B)).card + 2 ≤ 18 at hPrivate
    have hOrd := ordinary_private_card_add_degree_sum hB hLocal.1
    change (∑ w ∈ B, G.degree w) + (oneContact G B (univ \ B)).card = _ at hOrd
    have hCenter := single_le_sum (s := univ \ B) (f := fun w => (B.filter (G.Adj w)).card - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
    rw [filter_eq_self.mpr (fun w hw => (hOld w hw).1), hB9] at hCenter
    have hRows (w : Fin 67) (_ : w ∈ B) :
        G.degree w + (if w ∈ M then 4 else 0) + (if w = v then 3 else 0) ≤ 13 := by
      by_cases hwM : w ∈ M
      · have hw9 := (mem_filter.mp hwM).2
        have hEq := pure_vertex_degree_eq_bare_degree (hMPure w hwM)
        have hne : w ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ hwM)
        simp [hwM, hne, hEq, hw9]
      · by_cases heq : w = v
        · subst w
          simp [hwM]
          omega
        · simpa [hwM, heq] using c.degree_le_thirteen w
    have hSum := sum_le_sum hRows
    have hFM : B.filter (· ∈ M) = M := by ext w; exact mem_filter.trans (and_iff_right_of_imp (fun h => hMB h))
    have hFV : B.filter (· = v) = {v} := by
      ext w
      simp only [mem_filter, mem_singleton]
      exact ⟨And.right, fun h => ⟨h.symm ▸ (mem_inter.mp hvS).1, h⟩⟩
    simp only [sum_add_distrib, ← sum_filter, hFM, hFV, sum_const, smul_eq_mul, hB9, hM2, card_singleton,
      one_mul] at hSum
    omega
  have hNewBase (v : Fin 67) (hv : v ∈ S) : 3 + (if v ∈ N then 1 else 0) ≤ bareContacts G W v := by
    by_cases hvN : v ∈ N
    · have hThree := hNThree v hvN
      have hV := hSplit v hv
      have hEight := (hNTypes v hvN).1
      rw [if_pos hvN]
      omega
    · simpa [hvN] using hBase v hv
  have hLower := sum_le_sum hNewBase
  have hSN : S.filter (· ∈ N) = N := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_sdiff.mp h).1))
  simp only [sum_add_distrib, ← sum_filter, hSN, sum_const, smul_eq_mul, mul_one, hS4, hN2] at hLower
  have hExact : (∑ v ∈ S, bareContacts G W v) = 14 := by omega
  have hExactSlot (v : Fin 67) (hv : v ∈ S) : 3 + (if v ∈ N then 1 else 0) = bareContacts G W v :=
    (sum_eq_sum_iff_of_le hNewBase).mp (by
      simp only [sum_add_distrib, ← sum_filter, hSN, sum_const, smul_eq_mul, mul_one, hS4, hN2, hExact]) v hv
  refine ⟨hM2, hN2, ?_, ?_, ?_⟩
  · intro v hv
    have hvS := (mem_filter.mp hv).1
    have h9 := (mem_filter.mp hv).2
    have hvN : v ∉ N := fun h => (mem_sdiff.mp h).2 hv
    have hRow := hExactSlot v hvS
    rw [if_neg hvN] at hRow
    have hPart := hSplit v hvS
    omega
  · intro v hv
    have hvS := (mem_sdiff.mp hv).1
    have h8 := (hNTypes v hv).1
    have hRow := hExactSlot v hvS
    rw [if_pos hv] at hRow
    have hPart := hSplit v hvS
    exact ⟨h8, by omega⟩
  · have hEqual : (∑ w ∈ W, bareContacts G S w) = ∑ _w ∈ W, (2 : Nat) := by
      rw [sum_bareContacts_comm W S, sum_const, smul_eq_mul, hW7]
      exact hExact
    exact (sum_eq_sum_iff_of_le hWCap).mp hEqual

open Classical in
theorem Context.six_absent_nine_five_impossible (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hSix : ∃ v ∈ H, spokes G H v = 6)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 5) : False := by
  obtain ⟨w, hw, hw6⟩ := hSix
  have hw8 : bareDegree G w ≤ 8 := by
    have hTop := hGrade w hw
    have hNe : bareDegree G w ≠ 9 := fun h => hNoSix w hw h hw6
    omega
  have hWSupply : (H.filter (Bare G w)).card ≤ 2 := by
    have hSplit := bare_grade_spoke_split (G := G) (H := H) w
    change bareDegree G w = spokes G H w + (H.filter (Bare G w)).card at hSplit
    omega
  have hNoC6Mate {p : Fin 67} (hp : p ∈ H) (hp9 : bareDegree G p = 9) (hp5 : spokes G H p = 5) :
      w ∉ bareRow G p := by
    intro hW
    let S := bareRow G p ∩ H
    let M := S.filter fun v => bareDegree G v = 9
    let N := S \ M
    obtain ⟨_, _, hMSpoke, hNSpoke, _⟩ := c.six_absent_nine_five_saturated hSpokes hGrade hNoSix hp hp9 hp5
    have hWS : w ∈ S := mem_inter.mpr ⟨hW, hw⟩
    by_cases hWM : w ∈ M
    · have hFive := hMSpoke w hWM
      omega
    · have hThree := (hNSpoke w (mem_sdiff.mpr ⟨hWS, hWM⟩ : w ∈ N)).2
      omega
  have hEqual {p : Fin 67} (hp : p ∈ H) (hp9 : bareDegree G p = 9) (hp5 : spokes G H p = 5) :
      ((bareRow G p ∩ H) \ (bareRow G p ∩ H).filter (fun v => bareDegree G v = 9)) =
        H.filter (Bare G w) := by
    let B := bareRow G p
    let S := B ∩ H
    let M := S.filter fun v => bareDegree G v = 9
    let N := S \ M
    obtain ⟨_, hN2, hMSpoke, _, hCross⟩ := c.six_absent_nine_five_saturated hSpokes hGrade hNoSix hp hp9 hp5
    have hwB : w ∉ B := hNoC6Mate hp hp9 hp5
    have hwNe : w ≠ p := fun h => (show spokes G H p ≠ 6 by omega) (h ▸ hw6)
    have hCount : bareContacts G S w = 2 :=
      hCross w (mem_erase.mpr ⟨hwNe, mem_sdiff.mpr ⟨hw, hwB⟩⟩)
    have hSub : S.filter (Bare G w) ⊆ N := by
      intro v hv
      obtain ⟨hvS, hwv⟩ := mem_filter.mp hv
      have hvH := (mem_inter.mp hvS).2
      refine mem_sdiff.mpr ⟨hvS, ?_⟩
      intro hvM
      have hv9 := (mem_filter.mp hvM).2
      have hv5 := hMSpoke v hvM
      have hvw : Bare G v w := ⟨hwv.1.symm, fun ⟨x, hxv, hxw⟩ => hwv.2 ⟨x, hxw, hxv⟩⟩
      exact hNoC6Mate hvH hv9 hv5 (mem_filter.mpr ⟨mem_univ _, hvw⟩)
    have hNS : S.filter (Bare G w) = N := eq_of_subset_of_card_le hSub (by
      change N.card ≤ bareContacts G S w
      change N.card = 2 at hN2
      omega)
    have hSubset : N ⊆ H.filter (Bare G w) := hNS ▸ filter_subset_filter _ inter_subset_right
    change N = H.filter (Bare G w)
    change N.card = 2 at hN2
    exact eq_of_subset_of_card_le hSubset (hWSupply.trans hN2.symm.le)
  let S := bareRow G u ∩ H
  let M := S.filter fun v => bareDegree G v = 9
  let N := S \ M
  obtain ⟨hM2, hN2, hMSpoke, _, _⟩ := c.six_absent_nine_five_saturated hSpokes hGrade hNoSix hu hb hs
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < M.card by change M.card = 2 at hM2; omega)
  have hqS := (mem_filter.mp hq).1
  have hqH := (mem_inter.mp hqS).2
  have hq9 := (mem_filter.mp hq).2
  have hq5 := hMSpoke q hq
  have huq := (mem_filter.mp (mem_inter.mp hqS).1).2
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < N.card by change N.card = 2 at hN2; omega)
  have hEq : N = H.filter (Bare G w) := hEqual hu hb hs
  have hxIn : x ∈ H.filter (Bare G w) := hEq ▸ hx
  have hxQ : x ∈ (bareRow G q ∩ H) \ (bareRow G q ∩ H).filter (fun v => bareDegree G v = 9) :=
    (hEqual hqH hq9 hq5).symm ▸ hxIn
  have hux := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hx).1).1).2
  have hqx := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hxQ).1).1).2
  exact huq.2 ⟨x, hux.1.symm, hqx.1.symm⟩

#print axioms Context.six_absent_nine_five_local
#print axioms Context.six_absent_nine_five_spoke_grades
#print axioms Context.six_absent_nine_five_saturated
#print axioms Context.six_absent_nine_five_impossible

end Erdos151.Order67.TwelveHighTen

/- The ordinary low-degree inequality excludes bare degree nine. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split low_bare_contacts_after_enlargement
  tenExtraNeighbors ten_extra_neighbor_partition ten_bare_row_with_extras ten_centered_bare_sum_lower)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.six_low_degree_linear_bound (c : Context G H)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hNoFive : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 5)
    {u : Fin 67} (hu : u ∈ H) :
    ordinaryContacts G (lows H) u + 3 * bareDegree G u + spokes G H u +
      (if spokes G H u < 6 ∧ (bareDegree G u ≠ 8 ∨ G.degree u ≤ 10) then 1 else 0) ≤
      35 + (if ∀ w, G.Adj u w → Bare G u w then 1 else 0) := by
  let Pure := ∀ w, G.Adj u w → Bare G u w
  have hSp := hSpokes u hu
  have hB := hGrade u hu
  have hMin := hHigh u hu
  have hCut := bare_grade_spoke_split (G := G) (H := H) u
  have hLowIfPure (hp : Pure) : ordinaryContacts G (lows H) u = spokes G H u := by
    change ((lows H).filter (G.Adj u)).card = ((lows H).filter (Bare G u)).card
    congr 1
    ext v
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨hp v, fun h => h.1⟩
  have hCases : bareDegree G u = 6 ∨ bareDegree G u = 7 ∨ bareDegree G u = 8 ∨ bareDegree G u = 9 := by
    omega
  rcases hCases with h6 | h7 | h8 | h9
  · have hLow := c.six_ordinary_low_six_le_eleven hSpokes hGrade hu h6
    split <;> omega
  · have hLow := c.six_ordinary_low_seven_le_nine hSpokes hGrade hu h7
    by_cases hMany : 5 ≤ spokes G H u
    · have := c.six_ordinary_low_seven_ge_five hGrade h7 hMany
      split <;> omega
    · split <;> omega
  · obtain ⟨_, hSmall, hFour, hFive, _⟩ := c.six_absent_eight_ordinary_low_caps hSpokes hGrade hNoSix hu h8
    by_cases hS6 : spokes G H u = 6
    · have hp : Pure := fun _ hx => c.six_no_nine_six_eight_pure hSpokes hGrade hNoSix hu h8 hS6 hx
      have hLow := hLowIfPure hp
      rw [if_pos hp, if_neg (fun h => (Nat.ne_of_lt h.1) hS6)]
      omega
    by_cases hS5 : spokes G H u = 5
    · have := hFive hS5
      split <;> omega
    by_cases hS4 : spokes G H u = 4
    · have := (hFour hS4).2
      split <;> omega
    have hSL : spokes G H u ≤ 3 := by omega
    have hOrd := hSmall hSL
    by_cases hD : G.degree u ≤ 10
    · have hPart := ordinary_degree_high_low_partition G H u
      change ordinaryContacts G (lows H) u + ordinaryContacts G H u = G.degree u at hPart
      have hAllowed : bareContacts G H u ≤ ordinaryContacts G H u :=
        card_le_card (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩)
      split <;> omega
    · rw [if_neg (fun h => h.2.elim (fun h => h h8) hD)]
      omega
  · have hNS := hNoSix u hu h9
    have hNF := hNoFive u hu h9
    have hSL : spokes G H u ≤ 4 := by omega
    by_cases hS : 3 ≤ spokes G H u
    · have hp : Pure := fun _ hx => c.six_absent_nine_pure_of_three_or_more hSpokes hGrade hNoSix hu h9 hS hx
      have := hLowIfPure hp
      rw [if_pos hp]
      split <;> omega
    · have hLow := c.six_absent_nine_ordinary_low_le_four_add_pure hSpokes hGrade hNoSix hu h9
      split <;> omega

open Classical in
private theorem six_spoke_sum_eq {I : Finset (Fin 67)}
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) :
    (∑ v ∈ I ∩ H, spokes G H v) + spokeDeficit G H I 6 = 6 * (I ∩ H).card := by
  unfold spokeDeficit
  rw [← sum_add_distrib]
  calc
    _ = ∑ _v ∈ I ∩ H, (6 : Nat) := sum_congr rfl fun v hv =>
      Nat.add_sub_of_le (hSpokes v (mem_inter.mp hv).2)
    _ = _ := by simp [Nat.mul_comm]

open Classical in
theorem Context.six_absent_ten_no_eight_retained (c : Context G H)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hNoFive : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hu : u ∈ H \ I) (hKeep : 8 ≤ bareContacts G I u) : False := by
  let S := I ∩ H
  let L := I \ H
  let P := S.filter fun v => ∀ w, G.Adj v w → Bare G v w
  have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten hI hI10 (mem_sdiff.mp hu).2 hKeep
  have hRawSplit := c.many.raw_partition_bound I
  change _ ≤ 5 * L.card + ∑ v ∈ S, bareDegree G v at hRawSplit
  have hIpart : L.card + S.card = I.card := card_sdiff_add_card_inter I H
  have hMark := c.marked_ten_budget hSpokes (by decide) hI hI10 hu
  simp only [Nat.reduceSub, Nat.one_mul] at hMark
  change 63 + bareContacts G L u + S.card + spokeDeficit G H I 6 + _ ≤ 74 at hMark
  have hContactPart := bareContacts_partition (G := G) (I := I) (H := H) u
  change bareContacts G L u + bareContacts G S u = bareContacts G I u at hContactPart
  have hT : bareContacts G S u ≤ S.card := card_filter_le _ _
  have hLocal := ordinary_local_of_maximum_independent hI (hI10.trans c.ten.symm)
  have hPrivate := ordinary_private_budget_of_local c.many.fourFree hLocal
    ((filter_subset _ _).trans (show S ⊆ I from inter_subset_left)) (fun v hv => (mem_filter.mp hv).2)
  have hOrdKeep : bareContacts G L u ≤ (L.filter (G.Adj u)).card :=
    card_le_card (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩)
  have hOrd := ordinary_low_contacts_lower_bound hI hLocal.1
    (fun v _ => c.degree_le_thirteen v) (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2 hOrdKeep hPrivate
  change 134 + 15 * S.card + P.card + bareContacts G L u ≤
    (∑ v ∈ S, ordinaryContacts G (lows H) v) + 17 * I.card + 2 * H.card at hOrd
  rw [c.twelve] at hOrd
  have hRows (v : Fin 67) (hv : v ∈ S) :
      ordinaryContacts G (lows H) v + 3 * bareDegree G v + spokes G H v ≤
        35 + (if ∀ w, G.Adj v w → Bare G v w then 1 else 0) := by
    have hRow := c.six_low_degree_linear_bound hHigh hSpokes hGrade hNoSix hNoFive (mem_inter.mp hv).2
    omega
  have hSum := sum_le_sum hRows
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hSum
  have hSpokesSum := six_spoke_sum_eq (I := I) hSpokes
  change (∑ v ∈ S, spokes G H v) + spokeDeficit G H I 6 = 6 * S.card at hSpokesSum
  change _ + 3 * ∑ v ∈ S, bareDegree G v + ∑ v ∈ S, spokes G H v ≤ S.card * 35 + P.card at hSum
  omega

open Classical in
theorem Context.six_absent_degree_eight_degree_le_ten (c : Context G H)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hNoFive : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 5)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8) : G.degree u ≤ 10 := by
  have hExtra : (tenExtraNeighbors G u).card ≤ 2 := by
    apply extras_card_le_two_of_no_pair c.many.fourFree (Subset.rfl)
    intro T hT hInd
    by_contra! hLarge
    obtain ⟨X, hXT, hX2⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
    obtain ⟨hI, hSize, huI, _, hKeep, _⟩ := ten_bare_row_with_extras (H := H) u
      (hXT.trans hT) (hInd.mono (coe_subset.mpr hXT))
    exact c.six_absent_ten_no_eight_retained hHigh hSpokes hGrade hNoSix hNoFive hI
      (by omega) (mem_sdiff.mpr ⟨hu, huI⟩) (by omega)
  have hSize := ten_extra_neighbor_partition (G := G) u
  omega

open Classical in
theorem Context.six_grade_le_eight (c : Context G H)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9) (hSix : ∃ v ∈ H, spokes G H v = 6)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 8 := by
  by_contra! hLarge
  have hb : bareDegree G u = 9 := by have := hGrade u hu; omega
  have hNoSix (v : Fin 67) (hv : v ∈ H) (hb : bareDegree G v = 9) : spokes G H v ≠ 6 := fun hs =>
    c.six_no_grade_nine_six_spokes hSpokes hGrade hv hb hs
  have hNoFive (v : Fin 67) (hv : v ∈ H) (hb : bareDegree G v = 9) : spokes G H v ≠ 5 := fun hs =>
    c.six_absent_nine_five_impossible hSpokes hGrade hNoSix hSix hv hb hs
  let I := bareRow G u
  let S := I ∩ H
  let L := I \ H
  let P := S.filter fun v => ∀ w, G.Adj v w → Bare G v w
  let Q := S.filter fun v => spokes G H v < 6
  have hI9 : I.card = 9 := hb
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ I) : Bare G u v := (mem_filter.mp hv).2
  have huI : u ∉ I := fun h => G.irrefl (hOld u h).1
  have hKeep : bareContacts G I u = 9 := by
    change (I.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr hOld, hI9]
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hSize : J.card = 10 := by rw [hStep.size, hI9]
    have hLoss : bareContacts G I u - 1 ≤ bareContacts G J u := by
      simpa using low_bare_contacts_after_enlargement (H := ∅) u hStep
    have huJ : u ∉ J := by
      intro h
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (J.filter (Bare G u)).card by
        change 0 < bareContacts G J u; omega)
      have huv := (mem_filter.mp hv).2.1
      exact hJ h (mem_filter.mp hv).1 huv.ne huv
    exact c.six_absent_ten_no_eight_retained hHigh hSpokes hGrade hNoSix hNoFive
      hJ hSize (mem_sdiff.mpr ⟨hu, huJ⟩) (by omega)
  have hLSpoke : L.card = spokes G H u := by
    have hSplit : S.card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
    have hPart : L.card + S.card = I.card := card_sdiff_add_card_inter I H
    omega
  have hLowKeep : bareContacts G L u = L.card := by
    change (L.filter (Bare G u)).card = L.card
    rw [filter_eq_self.mpr (fun v hv => hOld v (mem_sdiff.mp hv).1)]
  have hPart : L.card + S.card = I.card := card_sdiff_add_card_inter I H
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
  have hMark := c.marked_budget hSpokes (by decide) hI (mem_sdiff.mpr ⟨hu, huI⟩)
  simp only [Nat.reduceSub, Nat.one_mul] at hMark
  change effective G I + bareContacts G L u + S.card + spokeDeficit G H I 6 + _ ≤ _ at hMark
  have hDelta : spokeDeficit G H I 6 ≤ 8 := by omega
  have hEff := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hEff
  have hCenter := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hRaw := c.many.raw_partition_bound I
  change _ ≤ 5 * L.card + ∑ v ∈ S, bareDegree G v at hRaw
  have hPrivate := ordinary_private_budget_of_local c.many.fourFree hLocal
    ((filter_subset _ _).trans (show S ⊆ I from inter_subset_left)) (fun _ hv => (mem_filter.mp hv).2)
  have hOrdKeep : L.card ≤ (L.filter (G.Adj u)).card := by
    rw [filter_eq_self.mpr (fun v hv => (hOld v (mem_sdiff.mp hv).1).1)]
  have hOrd := ordinary_low_contacts_lower_bound hI hLocal.1
    (fun v _ => c.degree_le_thirteen v) hu huI hOrdKeep hPrivate
  change 134 + 15 * S.card + P.card + L.card ≤
    (∑ v ∈ S, ordinaryContacts G (lows H) v) + 17 * I.card + 2 * H.card at hOrd
  rw [c.twelve] at hOrd
  have hRows (v : Fin 67) (hv : v ∈ S) :
      ordinaryContacts G (lows H) v + 3 * bareDegree G v + spokes G H v +
        (if spokes G H v < 6 then 1 else 0) ≤
        35 + (if ∀ w, G.Adj v w → Bare G v w then 1 else 0) := by
    have hvH := (mem_inter.mp hv).2
    have hRow := c.six_low_degree_linear_bound hHigh hSpokes hGrade hNoSix hNoFive hvH
    have hCase : bareDegree G v ≠ 8 ∨ G.degree v ≤ 10 := by
      by_cases hv8 : bareDegree G v = 8
      · exact Or.inr (c.six_absent_degree_eight_degree_le_ten hHigh hSpokes hGrade hNoSix hNoFive hvH hv8)
      · exact Or.inl hv8
    simpa [hCase] using hRow
  have hSum := sum_le_sum hRows
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hSum
  change _ + 3 * ∑ v ∈ S, bareDegree G v + (∑ v ∈ S, spokes G H v) + Q.card ≤
    S.card * 35 + P.card at hSum
  have hTotal := six_spoke_sum_eq (I := I) hSpokes
  change (∑ v ∈ S, spokes G H v) + spokeDeficit G H I 6 = 6 * S.card at hTotal
  have hAny (v : Fin 67) (hv : v ∈ S) :
      6 - spokes G H v ≤ if spokes G H v < 6 then 6 else 0 := by
    have := hSpokes v (mem_inter.mp hv).2
    split <;> omega
  have hAnySum := sum_le_sum hAny
  simp only [← sum_filter, sum_const, smul_eq_mul] at hAnySum
  change spokeDeficit G H I 6 ≤ Q.card * 6 at hAnySum
  omega

#print axioms Context.six_absent_ten_no_eight_retained
#print axioms Context.six_grade_le_eight

end Erdos151.Order67.TwelveHighTen
