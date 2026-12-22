import order67_lean.selection32.Range

/-! Criticality on an eight-link, retaining the original marked labels.
A single witness through the root suffices. No spanning premise is needed
for the local claims here. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Lower33
variable {G Q : Host} {x : V}

/-- The width needed with the sharper twelve-edge link cap. -/
theorem eight_width64 (k : K4Free G) (cap : Cap G) (hx : fives G x) :
    64 ≤ total (fun z => keep ((marked G).adj x z) (degree (J G) z : Int)) := by
  have cnt : count ((marked G).adj x) = 8 := (five_degrees k cap hx).2.1
  have base : total (fun z => keep ((marked G).adj x z) 8) = 64 := by
    rw [total_keep,cnt]
    decide
  rw [← base]
  apply total_le
  intro z
  by_cases e : (marked G).adj x z
  · have := minJ k z (five_crossing_free k cap hx e)
    simp only [keep,if_pos e]
    omega
  · simp [keep,e]

/-- With five bare edges the root has no marked spoke outside its
individual witnessing subgraph. -/
theorem five_spokes (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (w : Witness G Q) (s : support Q x) : Q.adj x = (marked G).adj x := by
  funext z
  apply propext
  refine ⟨fun e => w.1 e,?_⟩
  intro e
  apply Classical.byContradiction
  intro missing
  have lt : degree Q x < degree (marked G) x := count_lt (fun _ f => w.1 f) e missing
  have := minimum k w x s
  have := (five_degrees k cap hx).2.1
  omega

/-- The stronger obstruction to a split with just one offending chord
persists after including all ambient marked edges within the link. -/
theorem eight_no_split (k : K4Free G) (cap : Cap G) (hx : fives G x) :
    ¬ WitnessCore.Split (marked G) ((marked G).adj x) := by
  obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp hx.1
  rintro ⟨p,hp⟩
  apply WitnessCore.no_split w.2 s
  rw [five_spokes k cap hx w s]
  exact ⟨p,fun _ _ _ _ hi hj ij eq hu hv uv same =>
    hp hi hj (w.1 ij) eq hu hv (w.1 uv) same⟩

end Erdos151.Order67.Selection32
