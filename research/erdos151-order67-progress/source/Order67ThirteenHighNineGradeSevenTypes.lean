import Order67ThirteenHighNineGradeSevenExtras
import Order67ElevenHighThirteenAfterNine

/-! Saturated grade-seven types: (c,e) = (3,5) or (6,2). -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_symm_types {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzx, hzy⟩ => h.2 ⟨z, hzy, hzx⟩⟩

open Classical in
/-- A saturated grade-seven high that is bare to a high `u` has one of the two
possible low-spoke/low-extra types. -/
theorem grade_seven_saturates_types
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGradeAll : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u v : Fin 67} (hu : u ∈ H) (hv : v ∈ H)
    (hbareU : Bare G u v) (hv7 : bareDegree G v = 7)
    (hsat : ordinaryContacts G (lows H) v = 8) :
    (spokes G H v = 3 ∧
        ((lows H).filter (fun w => G.Adj v w ∧ ¬ Bare G v w)).card = 5) ∨
      (spokes G H v = 6 ∧
        ((lows H).filter (fun w => G.Adj v w ∧ ¬ Bare G v w)).card = 2) := by
  classical
  let E := (lows H).filter (fun w => G.Adj v w ∧ ¬ Bare G v w)
  have hPart := ordinary_low_eq_spokes_add_low_extras (G := G) (H := H) v
  change ordinaryContacts G (lows H) v = spokes G H v + E.card at hPart
  have hSplit := bare_grade_spoke_split (G := G) (H := H) v
  change bareDegree G v = spokes G H v + bareContacts G H v at hSplit
  have hHighBare : 1 ≤ bareContacts G H v := by
    change 1 ≤ (H.filter (Bare G v)).card
    exact card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, bare_symm_types hbareU⟩⟩
  by_cases hc3 : spokes G H v ≤ 3
  · have he5 := grade_seven_low_extras_le_five hG hNo14 hAlpha hLow hv7 hc3
    change E.card ≤ 5 at he5
    left
    constructor
    · omega
    · change E.card = 5
      omega
  · have hc4 : 4 ≤ spokes G H v := by omega
    have he2 := grade_seven_low_extras_le_two hG hNo14 hAlpha hLow hGradeAll
      hv hv7 hc4
    change E.card ≤ 2 at he2
    right
    constructor
    · omega
    · change E.card = 2
      omega

#print axioms grade_seven_saturates_types

end Erdos151.Order67.ElevenHighThirteen
