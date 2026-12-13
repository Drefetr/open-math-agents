import Order67ThirteenHighTenNoFiveFourPivotTerra
import Order67ThirteenHighTenNoFiveNineFourTerra
import Order67ThirteenHighTenOneHighNonbareLowBudget

/-! Ordinary-low row score after excluding grade-ten five-high vertices. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem no_five_ten_strong_high_row {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10) (cut : SixSpokesAboveEight G)
    (hHigh : ∀ v∈H,6≤bareDegree G v)
    (hNo : ∀ v∈H, bareDegree G v=10 → bareContacts G H v≠5)
    (hy : y∈H) (hd1 : 1≤bareContacts G H y) :
    ordinaryContacts G (lows H) y+2*bareDegree G y≤24 ∧
    (bareDegree G y≤8 → ordinaryContacts G (lows H) y+2*bareDegree G y=24 → 2≤bareContacts G H y) ∧
    (bareDegree G y=9 → ordinaryContacts G (lows H) y+2*bareDegree G y=24 → 3≤bareContacts G H y) ∧
    (bareDegree G y=10 → 6≤bareContacts G H y) ∧
    (bareDegree G y=6 → ordinaryContacts G (lows H) y≤11) ∧
    (bareDegree G y=6 → bareContacts G H y=1 → ordinaryContacts G (lows H) y≤10) := by
  have hb6 := hHigh y hy
  have hTop := (bare_degree_le_independence_number G y).trans_eq ha
  have hGrade := TenSlack.grade_budget ctx hH ha cut hy
  have hSplit := (bare_row_cut (G:=G) (H:=H) y).1
  rw [(bare_row_cut (G:=G) (H:=H) y).2] at hSplit
  change bareContacts G H y+spokes G H y=bareDegree G y at hSplit
  have hDegree := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card≤13) (ctx.no14 S hSafe)) y
  have hPart := degree_partition G H y
  have hBareOrd : bareContacts G H y≤ordinaryContacts G H y := card_le_card (fun z hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩)
  have hOrd : ordinaryContacts G (lows H) y+bareContacts G H y≤13 := by omega
  obtain ⟨_,_,hFive,hDegreeCap,hLowCap⟩ := initial_high_caps ctx hH ha hy
  have hD10 : bareDegree G y=10 → 6≤bareContacts G H y := by
    intro hg
    have d5 := grade_ten_needs_five_high_bare_contacts ctx ha hg
    have no := hNo y hy hg
    omega
  have hD9 : bareDegree G y=9 → 3≤bareContacts G H y := by intro hg; omega
  have hTenPure : bareDegree G y=10 → PureAt G y := by
    intro hg
    apply pure_of_no_independent_nonbare_neighbour
    intro T hT hi
    have hs := independent_extras_grade_budget (G:=G) (x:=y) ha hi hT
    omega
  have h84 : bareContacts G H y=4 → bareDegree G y=8 → ordinaryContacts G (lows H) y≤6 := by
    intro hd hg
    by_contra! hh
    exact four_contact_rich_forces_five_ten ctx hH ha cut hNo hy hd (Or.inl ⟨hg,by omega⟩)
  have h94 : bareContacts G H y=4 → bareDegree G y=9 → ordinaryContacts G (lows H) y≤5 := by
    intro hd hg
    exact nine_four_many_low_forces_five_ten ctx hH ha cut hNo hy hg hd
  by_cases hpure : PureAt G y
  · have hPur : purity G y=1 := by simp [purity,hpure]
    have hLow := RankTenLowDegreeLuna.pure_low_contacts_eq_spokes (H:=H) hpure
    omega
  · have hPur : purity G y=0 := by simp [purity,hpure]
    have h10 : bareDegree G y≠10 := fun hg => hpure (hTenPure hg)
    have hOne : bareContacts G H y=1 → bareDegree G y≤8 →
        2*(bareDegree G y-5)+ordinaryContacts G (lows H) y≤13 ∧
        (bareDegree G y≤7 → 2*(bareDegree G y-5)+ordinaryContacts G (lows H) y≤12) := by
      intro hd hb
      have h := one_high_low_score ctx ha hy hb6 hb hd
      rw [hPur] at h
      simpa using h
    have hThin : bareContacts G H y≤3 → bareDegree G y≤9 →
        2*(bareDegree G y-5)+ordinaryContacts G (lows H) y≤16-bareContacts G H y := by
      intro hd hb
      have h := thin_high_low_score ctx ha hb6 hb hd
        (fun hg => grade_nine_pure_of_at_most_three_high_bare_contacts ctx ha
          (fun v hv => (by decide : 5≤6).trans (hHigh v hv)) hg hd)
      rw [hPur] at h
      simpa using h
    by_cases hd1' : bareContacts G H y=1
    · have hb8 : bareDegree G y≤8 := by
        have hD9' := hD9
        omega
      have ho := hOne hd1' hb8
      omega
    · by_cases hd3 : bareContacts G H y≤3
      · have hb9 : bareDegree G y≤9 := by omega
        have ht := hThin hd3 hb9
        omega
      · by_cases hd4 : bareContacts G H y=4
        · have h8 := h84 hd4
          have h9 := h94 hd4
          by_cases hg8 : bareDegree G y=8
          · have := h8 hg8; omega
          · by_cases hg9 : bareDegree G y=9
            · have := h9 hg9; omega
            · omega
        · by_cases hg9 : bareDegree G y=9
          · simp [hg9,hPur] at hDegreeCap
            omega
          · omega

#print axioms no_five_ten_strong_high_row
end Erdos151.Order67.RankTenJoint
