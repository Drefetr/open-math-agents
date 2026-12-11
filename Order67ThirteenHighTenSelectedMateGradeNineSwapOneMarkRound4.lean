import Order67ThirteenHighTenSelectedMateGradeNineRowNoMarkRound4
/-! A saturated 8+9 high pair inserts exactly one seven-spoke high. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_grade_nine_row_swap_exactly_one_mark_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ p ∉ H, bareDegree G p ≤ 5)
    (hGrade : ∀ p ∈ H, bareDegree G p ≤ 9) (hH : H.card = 13)
    {y a x q s : Fin 67} (hyH : y ∈ H) (hy9 : bareDegree G y = 9)
    (hxH : x ∈ H) (hqH : q ∈ H)
    (hPair : (bareDegree G x = 8 ∧ bareDegree G q = 9) ∨
      (bareDegree G x = 9 ∧ bareDegree G q = 8))
    (hsH : s ∈ H) (hs7 : spokes G H s = 7)
    (hsJ : s ∈ insert x (insert q ((bareRow G y).erase a))) :
    (((insert x (insert q ((bareRow G y).erase a))) ∩ H).filter
      (fun p => spokes G H p = 7)).card = 1 := by
  let J := insert x (insert q ((bareRow G y).erase a))
  let M := (J ∩ H).filter (fun p => spokes G H p = 7)
  have hsM : s ∈ M := mem_filter.mpr ⟨mem_inter.mpr ⟨hsJ,hsH⟩,hs7⟩
  have hRow := thirteen_ten_grade_nine_bare_row_no_seven_mark_round4
    hG hNo14 hAlpha hLow hGrade hH hyH hy9
  have hBound : M.card ≤ 1 := by
    rcases hPair with hX | hQ
    · have hqNo : spokes G H q ≠ 7 := by
        intro hq7
        have hc := thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hGrade hqH hq7
        omega
      apply card_le_one.mpr
      intro p hp r hr
      have hpJ := (mem_inter.mp (mem_filter.mp hp).1).1
      have hrJ := (mem_inter.mp (mem_filter.mp hr).1).1
      have hpH := (mem_inter.mp (mem_filter.mp hp).1).2
      have hrH := (mem_inter.mp (mem_filter.mp hr).1).2
      have hp7 := (mem_filter.mp hp).2
      have hr7 := (mem_filter.mp hr).2
      have hpX : p = x := by
        change p ∈ insert x (insert q ((bareRow G y).erase a)) at hpJ
        rcases mem_insert.mp hpJ with he | hpJ
        · exact he
        rcases mem_insert.mp hpJ with he | hpJ
        · subst p; exact False.elim (hqNo hp7)
        · exact False.elim (hRow p (mem_inter.mpr ⟨mem_of_mem_erase hpJ,hpH⟩) hp7)
      have hrX : r = x := by
        change r ∈ insert x (insert q ((bareRow G y).erase a)) at hrJ
        rcases mem_insert.mp hrJ with he | hrJ
        · exact he
        rcases mem_insert.mp hrJ with he | hrJ
        · subst r; exact False.elim (hqNo hr7)
        · exact False.elim (hRow r (mem_inter.mpr ⟨mem_of_mem_erase hrJ,hrH⟩) hr7)
      exact hpX.trans hrX.symm
    · have hxNo : spokes G H x ≠ 7 := by
        intro hx7
        have hc := thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hGrade hxH hx7
        omega
      apply card_le_one.mpr
      intro p hp r hr
      have hpJ := (mem_inter.mp (mem_filter.mp hp).1).1
      have hrJ := (mem_inter.mp (mem_filter.mp hr).1).1
      have hpH := (mem_inter.mp (mem_filter.mp hp).1).2
      have hrH := (mem_inter.mp (mem_filter.mp hr).1).2
      have hp7 := (mem_filter.mp hp).2
      have hr7 := (mem_filter.mp hr).2
      have hpQ : p = q := by
        change p ∈ insert x (insert q ((bareRow G y).erase a)) at hpJ
        rcases mem_insert.mp hpJ with he | hpJ
        · subst p; exact False.elim (hxNo hp7)
        rcases mem_insert.mp hpJ with he | hpJ
        · exact he
        · exact False.elim (hRow p (mem_inter.mpr ⟨mem_of_mem_erase hpJ,hpH⟩) hp7)
      have hrQ : r = q := by
        change r ∈ insert x (insert q ((bareRow G y).erase a)) at hrJ
        rcases mem_insert.mp hrJ with he | hrJ
        · subst r; exact False.elim (hxNo hr7)
        rcases mem_insert.mp hrJ with he | hrJ
        · exact he
        · exact False.elim (hRow r (mem_inter.mpr ⟨mem_of_mem_erase hrJ,hrH⟩) hr7)
      exact hpQ.trans hrQ.symm
  have hPos : 0 < M.card := card_pos.mpr ⟨s,hsM⟩
  change M.card = 1
  omega

#print axioms thirteen_ten_grade_nine_row_swap_exactly_one_mark_round4
end
end Erdos151.Order67.ElevenHighThirteen
