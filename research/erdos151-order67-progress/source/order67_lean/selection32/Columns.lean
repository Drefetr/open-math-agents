import order67_lean.selection32.Bridge

/-! Check33.system's level −1 objective row as a sum of actual host
columns. The two endpoint deductions for one unordered edge may differ. -/
namespace Erdos151.Order67.Selection32.Columns
open Reduction Exterior41 Lower33
open scoped Classical
noncomputable section

/-- Sum one column per unordered edge of F. -/
def along (F : Host) (f : V → V → Int) : Int :=
  total fun x => total fun y => keep (F.adj x y ∧ x < y) (f x y)

def scale (r : PriceCase) : Int := if r.mode = .slack then 14*(r.N : Int)*r.U else 1

def target (r : PriceCase) : Int :=
  scale r * (87*1336) + if r.mode = .slack then 30*(r.N : Int)*r.U*32 else 0

def core (G : Host) (r : PriceCase) (v : V) : Int :=
  87*((degree G v : Int) + bareDegree G v) - 29*keep (outside G v) (j G v) +
  keep (highs G v) (116*(q (j G v) : Int) - phi (bareDegree G v) (j G v) -
    savedProfile G (35-r.bot) v)

def bareLoss (G : Host) (v : V) := keep (fives G v) (5 - (highBare G v : Int))

def vertexGain (G : Host) (r : PriceCase) (v : V) : Int :=
  let N := (r.N : Int)
  let U := (r.U : Int)
  let b := (bareDegree G v : Int)
  let t := (highBare G v : Int)
  let n := (bareTo G (active G) v : Int)
  let a := (into (marked G) (active G) v : Int)
  14*N*42*bareLoss G v + U*rootGain G v*max 0 (N-n) -
    21*N*16*keep (outside G v ∧ ¬ outerRoot G v) b -
    21*N*(b-n)*max 0 (4*n+2*a-16) - 60*N*keep (active G v) ((b-t-n)*a)

def vertex (G : Host) (r : PriceCase) (v : V) : Int :=
  scale r * core G r v - if r.mode = .slack then vertexGain G r v else bareLoss G v

/-- x is the possible active five. z is the other endpoint. -/
def markGain (G : Host) (r : PriceCase) (z : V) : Int :=
  21*(r.N : Int)*highBare G z*2 +
  60*(r.N : Int)*keep (active G z) ((bareDegree G z : Int)-highBare G z)

def bareGain (G : Host) (r : PriceCase) (z : V) : Int :=
  21*(r.N : Int)*highBare G z*4

def both (G : Host) (f : V → Int) (z x : V) : Int :=
  keep (fives G x) (f z) + keep (fives G z) (f x)

def mark (G : Host) (r : PriceCase) (z x : V) : Int :=
  keep (highs G z ∧ highs G x) (scale r * 14) -
    if r.mode = .slack then both G (markGain G r) z x else 0

def bare (G : Host) (r : PriceCase) (z x : V) : Int :=
  0 - if r.mode = .slack then both G (bareGain G r) z x else 0

def cutColumn (G : Host) (r : PriceCase) : Int :=
  scale r * (3*546 + 116*(if supportSize G = 24 then 1 else 0) - 174*parityUnit G r.mode)

def sum (G : Host) (r : PriceCase) : Int :=
  total (vertex G r) + along (marked G) (mark G r) + along (bareGraph G) (bare G r) +
    cutColumn G r


private theorem along_sub (F : Host) (f g : V → V → Int) :
    along F (fun z x => f z x - g z x) = along F f - along F g := by
  unfold along
  rw [← total_sub]
  apply total_congr
  intro z
  rw [← total_sub]
  apply total_congr
  intro x
  by_cases h : F.adj z x ∧ z < x <;> simp [keep,h]

private theorem along_zero (F : Host) : along F (fun _ _ => 0) = 0 := by
  simp [along,keep]

theorem both_sum (G F : Host) (f : V → Int) :
    along F (both G f) = total (fun z => (into F (fives G) z : Int) * f z) := by
  let g := fun z x => keep (fives G x) (f z)
  have split : along F (both G f) = along F g + along F (fun z x => g x z) := by
    unfold along
    rw [← total_add]
    apply total_congr
    intro z
    rw [← total_add]
    apply total_congr
    intro x
    by_cases h : F.adj z x ∧ z < x <;> simp [keep,h,both,g]
  rw [split]
  unfold along
  rw [transpose (fun z x => keep (F.adj z x ∧ z < x) (g x z)),← total_add]
  apply total_congr
  intro z
  unfold into
  rw [← total_add,← total_keep]
  apply total_congr
  intro x
  by_cases e : F.adj z x
  · have ne : z ≠ x := fun h => F.loopless x (h ▸ e)
    by_cases lt : z < x
    · simp [g,keep,e,lt,show ¬ x < z from fun h => Nat.lt_irrefl _ (Nat.lt_trans lt h)]
    · simp [g,keep,e,F.symm e,lt,show x < z from Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun h => ne (Fin.ext h.symm))]
  · simp [g,keep,e,show ¬ F.adj x z from fun h => e (F.symm h)]

private theorem hh (G : Host) (a : Int) :
    along (marked G) (fun x y => keep (highs G x ∧ highs G y) a) = a * MHH G := by
  unfold MHH along
  rw [edge_total,← total_mul]
  apply total_congr
  intro x
  rw [← total_mul]
  apply total_congr
  intro y
  change _ = a * keep (((marked G).adj x y ∧ highs G x ∧ highs G y) ∧ x < y) 1
  by_cases e : (marked G).adj x y <;> by_cases h : x < y <;>
    by_cases t : highs G x ∧ highs G y <;> simp [keep,h,t,e]

theorem core_sum (G : Host) (r : PriceCase) :
    total (core G r) = 87*W G - 58*M G + profile G (j G) - rowSaving G r := by
  have twice : total (fun z => keep (outside G z) (j G z)) = 2 * M G :=
    Weighted27.Ramsey.mass_edges (marked G) (outside G)
  unfold core
  rw [total_add,total_sub,total_mul,total_mul,twice]
  have eq : total (fun v => keep (highs G v) (116*(q (j G v) : Int) -
      phi (bareDegree G v) (j G v) - savedProfile G (35-r.bot) v)) =
      profile G (j G) - rowSaving G r := by
    unfold profile rowSaving uniformSaving highSum
    rw [← total_sub]
    apply total_congr
    intro v
    by_cases h : highs G v <;> simp [keep,h]
  rw [eq]
  unfold W
  omega


theorem gain_sum (G : Host) (r : PriceCase) :
    total (vertexGain G r) + along (marked G) (both G (markGain G r)) +
      along (bareGraph G) (both G (bareGain G r)) + 960*(r.N : Int)*r.U =
    slackGain G r.N r.U := by
  rw [both_sum,both_sum]
  unfold slackGain pathJ pathB bareCost recovery
  simp only [← total_mul,← total_sub,← total_add]
  apply congrArg (· + 960*(r.N : Int)*r.U)
  apply total_congr
  intro z
  have defeq : into (bareGraph G) (fives G) z = bareTo G (fives G) z := rfl
  simp only [vertexGain,bareLoss,markGain,bareGain,load,defeq]
  by_cases act : active G z
  · simp only [keep,if_pos act]
    grind only
  · simp only [keep,if_neg act]
    grind only


private theorem charge_split (G : Host) (r : PriceCase) :
    sum G r - target r = scale r * margin G r (rowSaving G r) -
      (if r.mode = .slack then slackGain G r.N r.U else bareCost G) := by
  have base : total (bareLoss G) = bareCost G := rfl
  unfold sum vertex mark bare
  rw [total_sub,total_mul,core_sum,along_sub,hh,along_sub,along_zero]
  unfold margin cutColumn target
  by_cases s : r.mode = .slack
  · simp only [if_pos s]
    rw [← gain_sum]
    grind only
  · simp only [if_neg s,along_zero,base]
    grind only

/-- The objective constraint with the same level −1 saving used by the
selection theorem. This is an exact identity in all three modes, without
any graph feasibility or numerical price hypotheses. -/
theorem objective_iff (G : Host) (r : PriceCase) :
    PriceInequality G r (rowSaving G r) ↔ target r ≤ sum G r := by
  rw [← Int.sub_nonneg,charge_split,Int.sub_nonneg]
  unfold PriceInequality scale
  split <;> simp_all

theorem objective {G : Host} {r : PriceCase}
    (price : PriceInequality G r (rowSaving G r)) :
    target r ≤ total (vertex G r) + along (marked G) (mark G r) +
      along (bareGraph G) (bare G r) + cutColumn G r :=
  (objective_iff G r).mp price

end
end Erdos151.Order67.Selection32.Columns
