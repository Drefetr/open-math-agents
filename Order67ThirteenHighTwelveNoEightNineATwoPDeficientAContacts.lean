import Order67ThirteenHighTwelveNoEightNineATwoPTwoDeficientSelectedPSupport
import Order67ThirteenHighTwelveNoEightNineAPTwoANeighbors
import Order67ThirteenHighTwelveNoEightAdjacentDExternalMissesP

/-! In the 2P/2D branch both D exterior degrees obey the P-terminal caps. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_deficient_a_contact_lower
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q ≤ 9) (hq6 : spokes G H q ≤ 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s ≤ 9) (hs6 : spokes G H s ≤ 6) (hqs : q ≠ s) :
    ∀ x ∈ ({q,s} : Finset (Fin 67)),
      1 ≤ ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).filter (Bare G x)).card ∧
      (¬ Bare G x p → 2 ≤ ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).filter (Bare G x)).card) ∧
      (¬ Bare G x r → 2 ≤ ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).filter (Bare G x)).card) := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hAsub : A ⊆ H := filter_subset _ _
  have hA9' : A.card = 9 := hA9
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hRelative (u w : Fin 67) (huH : u ∈ H) (hu10 : bareDegree G u = 10)
      (hwH : w ∈ H) (hw10 : bareDegree G w = 10) (huw : u ≠ w)
      (x : Fin 67) (hxH : x ∈ H) (hx9 : bareDegree G x ≤ 9) (hx6 : spokes G H x ≤ 6)
      (hxOther : x = q ∨ x = s) :
      1 ≤ (A.filter (Bare G x)).card ∧
        (¬ Bare G x u → 2 ≤ (A.filter (Bare G x)).card) := by
    have hTwo := rank_twelve_no_eight_nine_a_grade_ten_two_a_neighbors c hH hAlpha hSpokes hA9 huH hu10 hvH hvType.1 hvType.2
    change 2 ≤ (A.filter (Bare G u)).card at hTwo
    obtain ⟨a, haN⟩ := card_pos.mp (by omega : 0 < (A.filter (Bare G u)).card)
    have haA := (mem_filter.mp haN).1
    have haH := (mem_filter.mp haA).1
    have haType := (mem_filter.mp haA).2
    have hau := hSym u a (mem_filter.mp haN).2
    obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
      rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH haType.1 haType.2
    have huJ : u ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hau⟩, huH⟩)
    have hsupp := rank_twelve_no_eight_nine_a_two_p_two_deficient_selected_p_support c hH hAlpha hSpokes hA9
      huH hu10 hwH hw10 huw hqH hq9 hq6 hsH hs9 hs6 hqs haH haType.1 haType.2 hJ hJ11 hWidth hRet huJ
    have hxA : x ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
    have hxu : x ≠ u := by intro he; subst x; omega
    have hxa : x ≠ a := by intro he; subst x; omega
    have hxJ : x ∉ J := by
      intro hxJ
      have hxS : x ∈ (J ∩ H) \ {u} := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ, hxH⟩, by simp [hxu]⟩
      exact hxA (hsupp.1 hxS)
    have hSupport : J ∩ H ⊆ insert u A := by
      intro z hz
      by_cases he : z = u
      . exact mem_insert.mpr (Or.inl he)
      . exact mem_insert_of_mem (hsupp.1 (mem_sdiff.mpr ⟨hz, by simp [he]⟩))
    have hLower := rank_twelve_no_eight_p_terminal_exterior_a_contact_lower c hH hAlpha hSpokes
      huH hu10 haH haType.1 haType.2 hau hJ hLocal hJ11 hWidth hKeep hRet hSupport hxH hxJ hxa
    exact hLower
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  have hxH : x ∈ H := by rcases hx with rfl | rfl <;> assumption
  have hx9 : bareDegree G x ≤ 9 := by rcases hx with rfl | rfl <;> assumption
  have hx6 : spokes G H x ≤ 6 := by rcases hx with rfl | rfl <;> assumption
  have hpBound := hRelative p r hpH hp10 hrH hr10 hpr x hxH hx9 hx6 hx
  have hrBound := hRelative r p hrH hr10 hpH hp10 hpr.symm x hxH hx9 hx6 hx
  exact ⟨hpBound.1, hpBound.2, hrBound.2⟩

#print axioms rank_twelve_no_eight_nine_a_two_p_deficient_a_contact_lower
end Erdos151.Order67
