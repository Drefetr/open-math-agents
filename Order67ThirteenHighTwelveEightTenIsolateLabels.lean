import Order67ThirteenHighTwelveEightTenIsolatePairs

/-! If both exterior neighbors of an isolate meet two family highs, their types are `(10,7)`. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_eight_ten_isolate_pair_labels
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ eightTenHighs G H) (hIso : bareContacts G (eightTenHighs G H) v = 0)
    (hP4 : (J ∩ eightTenHighs G H).card = 4)
    (hRow : (J ∩ H) \ eightTenHighs G H = (H \ eightTenHighs G H).filter (Bare G v))
    (hGrade : (∑ x ∈ J ∩ H, bareDegree G x) = 60)
    (hSp : (∑ x ∈ J ∩ H, spokes G H x) = 46)
    (hTwo : ∀ x ∈ (H \ eightTenHighs G H).filter (Bare G v), 2 ≤ bareContacts G (eightTenHighs G H) x) :
    ∀ x ∈ (H \ eightTenHighs G H).filter (Bare G v), bareDegree G x = 10 ∧ spokes G H x = 7 := by
  let P := eightTenHighs G H
  let R := (H \ P).filter (Bare G v)
  let S := J ∩ H
  let T := J ∩ P
  have hPH : P ⊆ H := filter_subset _ _
  have hRowT : S \ T = R := by
    have hEq : S \ T = S \ P := by
      ext x
      simp only [S,T,mem_sdiff,mem_inter]
      tauto
    exact hEq.trans hRow
  have hT : T ⊆ S := fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hPH (mem_inter.mp hx).2⟩
  have hR2 : R.card = 2 := rank_twelve_eight_ten_isolate_neighbor_pair_card hv hIso
  have hG' : (∑ x ∈ T, bareDegree G x) = 40 := by
    calc
      _ = ∑ _x ∈ T, (10 : ℕ) := sum_congr rfl (fun x hx => (mem_filter.mp (mem_inter.mp hx).2).2.2)
      _ = _ := by simp [T,P,hP4]
  have hS' : (∑ x ∈ T, spokes G H x) = 32 := by
    calc
      _ = ∑ _x ∈ T, (8 : ℕ) := sum_congr rfl (fun x hx => (mem_filter.mp (mem_inter.mp hx).2).2.1)
      _ = _ := by simp [T,P,hP4]
  have hGr := sum_sdiff (f := bareDegree G) hT
  have hSpk := sum_sdiff (f := spokes G H) hT
  rw [hRowT,hG'] at hGr
  rw [hRowT,hS'] at hSpk
  change (∑ x ∈ S, bareDegree G x) = 60 at hGrade
  change (∑ x ∈ S, spokes G H x) = 46 at hSp
  rw [hGrade] at hGr
  rw [hSp] at hSpk
  have h7 (x : Fin 67) (hx : x ∈ R) : spokes G H x ≤ 7 := by
    obtain ⟨hxH,hxP⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    have hX8 := ctx.spokesCap x hxH
    have hx18 := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) hxH
    have hxTwo := hTwo x hx
    have hBound := card_le_card (filter_subset_filter (Bare G x) hPH)
    change bareContacts G P x ≤ bareContacts G H x at hBound
    obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) x
    have hNo : ¬ (spokes G H x = 8 ∧ bareDegree G x = 10) := fun h => hxP (mem_filter.mpr ⟨hxH,h.1,h.2⟩)
    change 2 ≤ bareContacts G P x at hxTwo
    omega
  obtain ⟨a,b,hab,hAB⟩ := card_eq_two.mp hR2
  have ha : a ∈ R := by rw [hAB]; exact mem_insert_self _ _
  have hb : b ∈ R := by rw [hAB]; simp
  have hAbs : a ∉ ({b} : Finset (Fin 67)) := fun h => hab (mem_singleton.mp h)
  rw [hAB,sum_insert hAbs,sum_singleton] at hGr hSpk
  have ha7 := h7 a ha
  have hb7 := h7 b hb
  have haHi := (mem_sdiff.mp (mem_filter.mp ha).1).1
  have hbHi := (mem_sdiff.mp (mem_filter.mp hb).1).1
  have ha18 := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) haHi
  have hb18 := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) hbHi
  have hna : ¬ (bareDegree G a = 11 ∧ spokes G H a = 7) := fun h =>
    rank_twelve_seven_eleven_impossible ctx hH hAlpha haHi h.1 h.2
  have hnb : ¬ (bareDegree G b = 11 ∧ spokes G H b = 7) := fun h =>
    rank_twelve_seven_eleven_impossible ctx hH hAlpha hbHi h.1 h.2
  intro x hx
  change x ∈ R at hx
  rw [hAB,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl <;> omega

#print axioms rank_twelve_eight_ten_isolate_pair_labels
end Erdos151.Order67
