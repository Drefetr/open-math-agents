import Order67ThirteenHighTwelveTwoMarkOutsideElevenImpossible
import Order67ThirteenHighTwelveTwoMarkUniqueTen
import Order67ThirteenHighTwelveNineSevenFourPrivate
import Order67ThirteenHighTwelveAfterIsolationNineSeven

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem two_mark_outside_four_private_lows
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hm : (H.filter fun u => spokes G H u = 8).card = 2)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTop : ∀ u ∈ H, bareDegree G u ≤ 10)
    (hTen : (H.filter fun u => bareDegree G u = 10).card ≤ 2)
    {x : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x)) (r : LocalEndpoint.Endpoint G H I)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6)
    (hxE : x ∉ e.J) (hM : e.marks ⊆ e.J) (hWidthE : e.width = 8)
    (hKeep : bareRow G x ∩ H ⊆ e.J)
    (hQ : ∀ z ∈ (e.J ∩ H) \ e.marks, bareDegree G z = 9 ∧ spokes G H z = 7)
    (hCols : ∀ z ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) z = 2)
    (hYQ : ∀ z ∈ (H \ e.J).erase x, bareDegree G z = 9 ∧ spokes G H z = 7)
    (hxR : x ∈ r.J) (hYR : (H \ e.J).erase x ⊆ r.J) (hrEx : r.lowExcess = 0) :
    ∀ y ∈ (H \ e.J).erase x, 4 ≤ (privateHighLows G H y).card := by
  have hUnique := two_mark_root_only_grade_ten hIso e hQ hYQ
  intro y hyY
  have hyH := (mem_sdiff.mp (mem_erase.mp hyY).2).1
  obtain ⟨hy9,hy7⟩ := hYQ y hyY
  obtain ⟨f,hyF,hKeepF,hCases⟩ := nine_seven_endpoint ctx hH hAlpha hIso (Or.inl hm) hGrade hTop hTen hyH hy9 hy7
  rcases hCases with h11 | h12
  · obtain ⟨hn,hw,hk1,hkCount⟩ := h11
    let F := (f.J ∩ H).filter fun u => bareDegree G u = 10
    change f.markCount ≤ F.card at hkCount
    have hSub : F ⊆ {x} := by
      intro z hz
      have hz' := mem_filter.mp hz
      exact mem_singleton.mpr (hUnique z (mem_inter.mp hz'.1).2 hz'.2)
    have hF1 : F.card ≤ 1 := by simpa using card_le_card hSub
    have hFpos : 0 < F.card := by omega
    obtain ⟨z,hz⟩ := card_pos.mp hFpos
    have hzx : z = x := mem_singleton.mp (hSub hz)
    have hxF : x ∈ f.J := hzx ▸ (mem_inter.mp (mem_filter.mp hz).1).1
    have hk : f.markCount = 1 := by omega
    exact (two_mark_outside_one_mark_eleven_impossible ctx hH hAlpha hP hIso hm hGrade e f r
      hxH hx10 hx6 hxE hM hWidthE hKeep hQ hCols hYQ hyY hyF hxF hn hw hk hxR hYR hrEx).elim
  · obtain ⟨hn,hw,hk,hd⟩ := h12
    have hMarks : f.marks.card = 2 := hm
    have hk2 : f.markCount = 2 := by omega
    have hDef : f.deficit = 0 := by omega
    exact nine_seven_twelve_two_marks_four_private_lows ctx hH f hyH hy9 hy7 hyF hn hw hk2 hDef

#print axioms two_mark_outside_four_private_lows
end Erdos151.Order67.AfterIsolation
