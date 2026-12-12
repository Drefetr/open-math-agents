import Order67ThirteenHighTwelveNineSevenThreePrivate
import Order67ThirteenHighTwelveTwoMarkTerminalCap
import Order67ThirteenHighTwelveAfterIsolationNineSeven
import Order67ThirteenHighTwelveAfterIsolationRawBound

/-! Each old (9,7) neighbor has a genuine eleven-vertex probe retaining x and an outside neighbor. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem two_mark_old_probe_eleven_with_grade_count
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hMarks : (H.filter fun u => spokes G H u = 8).card = 2)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTop : ∀ u ∈ H, bareDegree G u ≤ 10)
    (hTen : (H.filter fun u => bareDegree G u = 10).card ≤ 2)
    {x a : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (hxH : x ∈ H) (hx6 : spokes G H x = 6)
    (ha : a ∈ bareRow G x ∩ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hOld : bareContacts G ((H \ e.J).erase x) a = 1) :
    ∃ y ∈ (H \ e.J).erase x, Bare G a y ∧
      ∃ f : LocalEndpoint.Endpoint G H (bareRow G a), a ∉ f.J ∧ x ∈ f.J ∧ y ∈ f.J ∧
        bareRow G a ∩ H ⊆ f.J ∧ f.J.card = 11 ∧ f.width = 6 ∧
        1 ≤ f.markCount ∧ f.markCount ≤ 2 ∧
        f.markCount ≤ ((f.J ∩ H).filter fun u => bareDegree G u = 10).card ∧
        (f.markCount = 1 → f.deficit = 1 ∧ f.lowExcess = 0 ∧ f.raw = 79 ∧
          3 ≤ (privateHighLows G H a).card) := by
  have haH := (mem_inter.mp ha).2
  have hxa := (mem_filter.mp (mem_inter.mp ha).1).2
  have hSymm {p q : Fin 67} (h : Bare G p q) : Bare G q p :=
    ⟨h.1.symm,fun ⟨t,hqt,hpt⟩ => h.2 ⟨t,hpt,hqt⟩⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < bareContacts G ((H \ e.J).erase x) a by omega)
  obtain ⟨hyY,hay⟩ := mem_filter.mp hy
  have hyH := (mem_sdiff.mp (mem_erase.mp hyY).2).1
  obtain ⟨f,haJ,hKeep,hCases⟩ := nine_seven_endpoint ctx hH hAlpha hIso (Or.inl hMarks) hGrade hTop hTen haH ha9 ha7
  have hxOld : x ∈ bareRow G a ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hSymm hxa⟩,hxH⟩
  have hyOld : y ∈ bareRow G a ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hay⟩,hyH⟩
  have hxJ := hKeep hxOld
  have hyJ := hKeep hyOld
  have hxSelected : x ∈ f.J ∩ H := mem_inter.mpr ⟨hxJ,hxH⟩
  have hxDef := single_le_sum (s := f.J ∩ H) (f := fun z => 7 - spokes G H z)
    (fun _ _ => Nat.zero_le _) hxSelected
  change 7 - spokes G H x ≤ f.deficit at hxDef
  have hDef1 : 1 ≤ f.deficit := by omega
  rcases hCases with h11 | h12
  · obtain ⟨hn,hw,hk1,hkt⟩ := h11
    have ht : ((f.J ∩ H).filter fun u => bareDegree G u = 10).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ inter_subset_right)).trans hTen
    have hk2 : f.markCount ≤ 2 := by omega
    refine ⟨y,hyY,hay,f,haJ,hxJ,hyJ,hKeep,hn,hw,hk1,hk2,hkt,?_⟩
    intro hk
    obtain ⟨hSize,_,hRet,hContacts⟩ := f.bare_row_bounds
    rw [ha9,hn] at hSize
    rw [ha7] at hRet
    have hFloor : f.floor = 74 := by simp [LocalEndpoint.Endpoint.floor,hn]
    have hBudget := f.isolated_budget ctx hH hIso haH haJ
    rw [hFloor,if_neg (by omega : spokes G H a ≠ 8)] at hBudget
    have hMarksF : f.marks.card = 2 := hMarks
    have hd : f.deficit = 1 ∧ f.lowExcess = 0 := by omega
    have hRawLow := f.raw_root_floor ctx haH haJ
    rw [hFloor] at hRawLow
    have hRawUp := f.gen03_isolated_raw_bound ctx hIso hGrade
    have hr : f.raw = 79 := by omega
    exact ⟨hd.1,hd.2,hr,nine_seven_eleven_one_mark_three_private_lows ctx hH hAlpha f haH ha9 ha7 hxSelected hx6 hn hw hk⟩
  · have hm : f.marks.card = 2 := hMarks
    omega

#print axioms two_mark_old_probe_eleven_with_grade_count
end Erdos151.Order67.AfterIsolation
