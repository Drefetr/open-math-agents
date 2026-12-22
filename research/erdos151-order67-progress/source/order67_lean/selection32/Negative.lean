import order67_lean.selection32.Selection32

namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Lower33 ComparisonFloors Weighted27.Ramsey

/-- A later marked neighbour would make an eighth marked spoke. -/
theorem reject_later {G : Host} {v y : V} {Y : Set67}
    (k : K4Free G) (cap : Cap G) (h : highs G v)
    (sub : ∀ x, Y x → outside G x) (seven : count (Selection32.link G Y v) = 7)
    (late : ¬ Y y) (edge : (marked G).adj v y) : False :=
  (seven_isolated k cap h sub seven).1 y late edge

theorem reject_active {G : Host} {v y : V} {Y : Set67}
    (k : K4Free G) (cap : Cap G) (h : highs G v)
    (sub : ∀ x, Y x → outside G x) (seven : count (Selection32.link G Y v) = 7)
    (act : active G y) (edge : (marked G).adj v y) : False :=
  (seven_isolated k cap h sub seven).2 y act edge

/-- A missing bit on all three copies cannot occur on a reused chord. -/
theorem reject_chord {G : Host} {v x y : V} {Y : Set67} {c : Triple}
    (need : Needed G Y c) (late : ¬ Y v) (hx : Selection32.link G Y v x)
    (hy : Selection32.link G Y v y) (e : G.adj x y) (none : ¬ Covered c x y) : False :=
  none (need v late x y (link_chord hx hy e) hx.2 hy.2)

/-- The two possible first-spoke conventions in Check33.saved. -/
theorem price_values :
    (List.range 8).map q = [0,0,0,0,2,2,3,5] ∧
    (List.range 8).map (fun z => saved 7 z 11) = [357,335,306,265,204,170,102,102] ∧
    (List.range 8).map (fun z => saved 7 z 6) = [357,335,306,265,255,238,238,238] ∧
    (List.range' 52 15).map (val strong12) =
      [190,201,213,225,237,250,261,275,289,303,319,334,350,365,381] := by
  decide +kernel

example : Domain 18 27 18 9 ∧ ¬ ∃ c ∈ rows.tail, c.Fits 18 27 9 := witness_missing33

end Erdos151.Order67.Selection32
