import Order67ThirteenHighTwelveNoEightThreePASevenHighActiveSingleton

/-! Every P probe selects the active singleton and retains its old high row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_three_p_a_probe_selects_active_singleton
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {a p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hTind : G.IsIndepSet T) (hT4 : T.card = 4) (haT : a ∈ T)
    (hpT : p ∈ T) (hpNe : p ≠ a)
    (hTypes : ∀ z ∈ T, z ≠ a → bareDegree G z = 10 ∧ spokes G H z = 5)
    (hwU : w ∈ H \ T) (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haFew : bareContacts G (H \ T) a ≤ 2) (hGrade : ∀ z ∈ H \ T, bareDegree G z ≤ 9) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ w ∈ J ∧
      1 ≤ bareContacts G (H \ T) w ∧ (bareRow G p ∩ H) ⊆ J := by
  have hpType := hTypes p hpT hpNe
  have hpH := hTH hpT
  have hOldGrade : ∀ x ∈ bareRow G p ∩ H, bareDegree G x ≤ 9 := by
    intro x hx
    have hxB := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hpx := (mem_filter.mp hxB).2
    have hxT : x ∉ T := by
      intro hxT
      exact (hTind hpT hxT hpx.1.ne) hpx.1
    exact hGrade x (mem_sdiff.mpr ⟨ hxH, hxT ⟩)
  obtain ⟨ J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_three_p_five_spoke_seven_high_successor c hH hAlpha hSpokes hpH hpType.1 hpType.2 hOldGrade
  have hpJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) p)
  have hNoP : ∀ q ∈ T, q ≠ a → q ∉ J := by
    intro q hqT hqNe
    exact rank_twelve_three_p_seven_high_no_other_p c hH hAlpha hSpokes hTH hTind hT4
      haT hqT hqNe hTypes hpH hJ hJ11 hWidth (by omega)
  have hSelected : J ∩ T ⊆ ({a} : Finset (Fin 67)) := by
    intro q hq
    have hqJ := (mem_inter.mp hq).1
    have hqT := (mem_inter.mp hq).2
    by_cases he : q = a
    . simp [he]
    . exact False.elim ((hNoP q hqT he) hqJ)
  have hJGrade : ∀ z ∈ J ∩ (H \ T), bareDegree G z ≤ 9 := by
    intro z hz
    exact hGrade z (mem_inter.mp hz).2
  have hActive := rank_twelve_three_p_a_seven_high_forces_active_singleton c hH hAlpha hSpokes
    hTH hT4 haT hpT hpJ hwU hCross haFew hJ hLocal hJ11 (by omega) hWidth hSelected hJGrade
  exact ⟨ J, hJ, hActive.1, hActive.2, hKeep ⟩

#print axioms rank_twelve_three_p_a_probe_selects_active_singleton
end Erdos151.Order67
