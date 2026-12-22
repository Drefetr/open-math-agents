import Order67ThirteenHighTwelveNoEightThreePAProbeActive

/-! The A-type profile is impossible when all exterior highs have grade at most nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_three_p_a_no_exterior_ten_impossible
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {a w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hTind : G.IsIndepSet T) (hT4 : T.card = 4) (haT : a ∈ T)
    (hP3 : ((T.erase a).filter (fun z => bareDegree G z = 10)).card = 3)
    (hTypes : ∀ z ∈ T, z ≠ a → bareDegree G z = 10 ∧ spokes G H z = 5)
    (hwU : w ∈ H \ T) (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haFew : bareContacts G (H \ T) a ≤ 2) (hGrade : ∀ z ∈ H \ T, bareDegree G z ≤ 9) : False := by
  have hPN : ((T.erase a).filter (fun z => bareDegree G z = 10)).Nonempty := card_pos.mp (by omega)
  obtain ⟨ p, hp ⟩ := hPN
  have hpE := (mem_filter.mp hp).1
  have hpNe := ne_of_mem_erase hpE
  have hpT := mem_of_mem_erase hpE
  obtain ⟨ J, hJ, hwJ, hActive, hKeep ⟩ := rank_twelve_three_p_a_probe_selects_active_singleton
    c hH hAlpha hSpokes hTH hTind hT4 haT hpT hpNe hTypes hwU hCross haFew hGrade
  have hYpos : ((H \ T).filter (Bare G w)).Nonempty := card_pos.mp (by change 0 < bareContacts G (H \ T) w; omega)
  obtain ⟨ y, hy ⟩ := hYpos
  have hyU := (mem_filter.mp hy).1
  have hwy := (mem_filter.mp hy).2
  have hyw : y ≠ w := hwy.1.ne.symm
  have hy2 := hCross y hyU hyw
  have hNotSub : ¬ T.filter (Bare G y) ⊆ ({a} : Finset (Fin 67)) := by
    intro hs
    have hc := card_le_card hs
    change bareContacts G T y ≤ ({a} : Finset (Fin 67)).card at hc
    simp only [card_singleton] at hc
    omega
  obtain ⟨ q, hq, hqa ⟩ := not_subset.mp hNotSub
  have hqT := (mem_filter.mp hq).1
  have hyq := (mem_filter.mp hq).2
  have hqNe : q ≠ a := by intro he; subst q; exact hqa (mem_singleton_self a)
  have hqy : Bare G q y := ⟨ hyq.1.symm, fun ⟨ z, hqz, hyz ⟩ => hyq.2 ⟨ z, hyz, hqz ⟩ ⟩
  obtain ⟨ K, hK, hwK, _, hKeepK ⟩ := rank_twelve_three_p_a_probe_selects_active_singleton
    c hH hAlpha hSpokes hTH hTind hT4 haT hqT hqNe hTypes hwU hCross haFew hGrade
  have hyH := (mem_sdiff.mp hyU).1
  have hyK := hKeepK (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hqy ⟩, hyH ⟩)
  exact (hK hwK hyK hwy.1.ne) hwy.1

#print axioms rank_twelve_no_eight_three_p_a_no_exterior_ten_impossible
end Erdos151.Order67
