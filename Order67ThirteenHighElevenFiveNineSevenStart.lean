import Order67ThirteenHighElevenFiveNoDegreeTen

/-! The first successor step for a (9,7) high in the five-isolate branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
/-- In the exactly-five isolated-hub branch, a high of profile (9,7) has a
bare nine-neighborhood that is not ordinary-local. -/
theorem rank_eleven_five_eights_nine_seven_bare_set_not_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (_hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) :
    ¬ OrdinaryLocal G (ManyHigh.bareRow G p) := by
  let B := ManyHigh.bareRow G p
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hB9 : B.card = 9 := (TwelveHighUpper.bare_row_card p).trans hp9
  have hpNotB : p ∉ B := by
    intro hpB
    exact ((mem_filter.mp hpB).2.1).ne rfl
  have hWidth : (B ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    change (B ∩ H).card + spokes G H p = bareDegree G p at hCut
    omega
  have hLowCount : (B \ H).card = 7 := by
    have h := card_sdiff_add_card_inter B H
    omega
  have hContacts : bareContacts G B p = 9 := by
    change (B.filter (Bare G p)).card = 9
    have hFilter : B.filter (Bare G p) = B := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    rw [hFilter, hB9]
  have hRawLow : (∑ x ∈ B \ H, bareDegree G x) ≤ 35 := by
    have hEach : ∀ x ∈ B \ H, bareDegree G x ≤ 5 := by
      intro x hx
      exact c.lowGrade x (mem_sdiff.mp hx).2
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hLowCount] at h
    omega
  have hRawHigh : (∑ x ∈ B ∩ H, bareDegree G x) ≤ 20 := by
    have hEach : ∀ x ∈ B ∩ H, bareDegree G x ≤ 10 := by
      intro x hx
      have hxH := (mem_inter.mp hx).2
      have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
      by_contra! h11
      have hx11 : bareDegree G x = 11 := by omega
      exact (rank_eleven_five_eights_no_bare_degree_eleven c hH hAlpha hMany hxH hx11).elim
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hWidth] at h
    omega
  have hRawSplit := sum_sdiff (f := fun x => bareDegree G x)
    (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ x ∈ B \ H, bareDegree G x) + (∑ x ∈ B ∩ H, bareDegree G x) =
    ∑ x ∈ B, bareDegree G x at hRawSplit
  have hRaw : (∑ x ∈ B, bareDegree G x) = effective G B +
      (∑ x ∈ univ \ B, (bareContacts G B x - 2)) := by
    exact bareDegree_sum_eq_effective_add_excess hB
  have hEx : 7 ≤ (∑ x ∈ univ \ B, (bareContacts G B x - 2)) := by
    have hSingle := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ p, hpNotB⟩)
    rw [hContacts] at hSingle
    exact hSingle
  intro hLocal
  have hFloor : 52 ≤ effective G B := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
  omega

/-- Consequently the first ordinary enlargement is a ten-set, retaining at
least six of the seven low spokes of the (9,7) center. -/
theorem rank_eleven_five_eights_nine_seven_ten_successor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧
      6 ≤ bareContacts G (K \ H) p := by
  classical
  let B := ManyHigh.bareRow G p
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hB9 : B.card = 9 := (TwelveHighUpper.bare_row_card p).trans hp9
  have hNonlocal := rank_eleven_five_eights_nine_seven_bare_set_not_local
    c hH hAlpha hMany hpH hp9 hp7
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hB hNonlocal
  refine ⟨K, hK, ?_, ?_⟩
  · rw [hStep.size, hB9]
  · let C := (ElevenHighThirteen.lows H).filter (Bare G p)
    have hCcard : C.card = 7 := by
      change spokes G H p = 7
      simpa [C, spokes] using hp7
    have hCsubset : C ⊆ B := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
    have hLoss : (C \ K).card ≤ 1 := by
      have hSub : C \ K ⊆ B \ K := by
        intro x hx
        exact mem_sdiff.mpr ⟨hCsubset (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      exact (card_le_card hSub).trans hStep.lost
    have hRet : 6 ≤ (C ∩ K).card := by
      have hPart := card_sdiff_add_card_inter C K
      change (C \ K).card + (C ∩ K).card = C.card at hPart
      omega
    have hContactSub : C ∩ K ⊆ (K \ H).filter (Bare G p) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      have hxK := (mem_inter.mp hx).2
      have hxLow := (mem_sdiff.mp (mem_filter.mp hxC).1).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxK, hxLow⟩, (mem_filter.mp hxC).2⟩
    have h := card_le_card hContactSub
    change (C ∩ K).card ≤ bareContacts G (K \ H) p at h
    omega

#print axioms rank_eleven_five_eights_nine_seven_ten_successor
#print axioms rank_eleven_five_eights_nine_seven_bare_set_not_local

end Erdos151.Order67
