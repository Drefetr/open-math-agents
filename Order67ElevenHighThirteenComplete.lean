import Order67ElevenHighThirteenAfterNine
import Order67ElevenHighThirteenEightSpokes
import Order67ElevenHighThirteenFinish
import Order67ElevenHighThirteenIsolation
import Order67ElevenHighThirteenNine
import Order67ElevenHighThirteenRawTerminal

/-! Compose the remaining eleven-high rank-thirteen reductions. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

open Classical in
theorem Context.thirteen_impossible_of_nine_spoke_rigidity
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (c : Context G H)
    (hAlpha : G.indepNum = 13)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9) : False := by
  have hGrade (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 12 :=
    c.thirteen_bare_grade_le_twelve_of_nine_rigid hAlpha hSpoke hNine hv
  have hAdded (v : Fin 67) (hv : v ∈ H) : bareDegree G v + spokes G H v ≤ 18 :=
    c.thirteen_grade_add_spokes_le_eighteen hAlpha hSpoke hNine hv
  have hEqType (v : Fin 67) (hv : v ∈ H) (hSum : bareDegree G v + spokes G H v = 18) :
      8 ≤ spokes G H v := by
    by_contra! hSmall
    have hCap := hGrade v hv
    have hLower : 6 ≤ spokes G H v := by omega
    have hEleven := c.thirteen_bare_grade_le_eleven_of_six_spokes hAlpha hSpoke hNine hv hLower
    have hSeven : spokes G H v = 7 := by omega
    have hTen := c.thirteen_seven_spokes_grade_le_ten hAlpha hSpoke hNine hv hSeven
    omega
  have hEight (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 8 :=
    c.thirteen_spokes_eight_from_grade_bounds hAlpha hSpoke hGrade hAdded hEqType hv
  have hAtLeastEight (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
      8 ≤ ((I ∩ H).filter (fun v => spokes G H v = 8)).card :=
    c.thirteen_selected_eight_spokes_ge_eight hAlpha hEight hI hI13
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hCount := (hAtLeastEight I hMax.isIndepSet (hMax.card_eq.trans hAlpha)).trans
    (card_le_card (filter_subset_filter _ inter_subset_right))
  exact c.thirteen_impossible_of_eight_spoke_count_and_isolation hAlpha hEight
    (fun _ hu hu8 _ hv hBare =>
      c.thirteen_eight_spokes_no_high_of_eight_bound hAlpha hEight hAtLeastEight hu hv hu8 hBare) hCount

#print axioms Context.thirteen_impossible_of_nine_spoke_rigidity

theorem Context.thirteen_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : Context G H) (hAlpha : G.indepNum = 13) : False :=
  c.thirteen_impossible_of_nine_spoke_rigidity hAlpha (c.thirteen_spokes_nine hAlpha)
    (fun _ hv hNine => c.thirteen_nine_spokes_grade hAlpha hv hNine)

#print axioms Context.thirteen_impossible

end Erdos151.Order67.ElevenHighThirteen

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem safe_fourteen_of_eleven_highs_of_independence_thirteen {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 11) (hAlpha : G.indepNum = 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := univ.filter fun v => 6 ≤ bareDegree G v
  have hLowGrade (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  let c : ElevenHighThirteen.Context G H :=
    ⟨hG, hNo14, hHigh, fun _ hv => (mem_filter.mp hv).2, hLowGrade⟩
  exact c.thirteen_impossible hAlpha

theorem transversal_le_53_of_eleven_highs_of_independence_thirteen {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 11) (hAlpha : G.indepNum = 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_eleven_highs_of_independence_thirteen hG hHigh hAlpha)

#print axioms transversal_le_53_of_eleven_highs_of_independence_thirteen

end Erdos151.Order67
