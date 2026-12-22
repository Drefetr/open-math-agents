import Order67ThirteenHighTenExteriorPhysicalRows
import Order67ThirteenHighTenCrossBudget

/-! A row bound that charges three per high contact and nine per grade bonus. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem six_weighted_row {G : Graph} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (high : ∀ v∈H,6≤bareDegree G v)
    (vh : v∈H) (pos : 1≤bareContacts G H v) :
    9*(bareDegree G v-5)+2*(ordinaryContacts G (lows H) v-purity G v)≤38+3*bareContacts G H v := by
  obtain ⟨_,cap,thin,_,lo⟩ := initial_high_caps c hH ha vh
  have g := (le_min_iff.mp cap).1
  have gv := high v vh
  have sum := grade_budget c hH ha cut vh
  have split := ManyHigh.bare_row_cut (G:=G) (H:=H) v
  by_cases big : 4≤bareContacts G H v
  · split_ifs at lo <;> omega
  have small : bareContacts G H v≤3 := by omega
  have h := eight_exterior_physical_row c hH ha high vh pos (by omega) true true
    (fun _ => rfl) (fun _ _ => rfl)
  simp only [EightExterior.rowOK,decide_eq_true_eq] at h
  have a := h.2.2.2.2.2.2.2.2.2.2.1 small
  have b := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases nine : bareDegree G v=9
  · have := b nine small
    omega
  have := thin (by omega)
  omega

#print axioms six_weighted_row
end Erdos151.Order67.TenSlack
