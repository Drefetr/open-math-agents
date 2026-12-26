import Witness16.ProgramChecks
import order67_lean.master.PairFrontier
import order67_lean.master.SmallScreenDensity

/-!
Each actual heavy mask meets three sets of clauses. Check two consequences
on the same mask. First, the ordinary local score is controlled. Second,
if every forced path contains all the light positions, a smaller symmetric
fee suffices, with a better global ratio.
-/
namespace Erdos151.Witness16
open Order67 Order67.Reduction Order67.Exterior41 Order67.PathRank
open Order67.LowerDensity Order67.Master Order67.Master.PairGame

/-- Fee from the heavy end of a light-heavy edge to the light end.
The arguments count common neighbours and heavy common neighbours. -/
def fee (p j : Nat) : Int :=
  if p = 2 then if j = 2 then 1 else 0
  else if p = 3 then if j < 2 then 3 else 2
  else if p = 4 ∧ j = 4 then 3 else 0

def entry (r : List Nat) (m : Nat) (i : Site r) : Int :=
  let row := r.get i
  let cost := fee (bits r.length row) (bits r.length (row &&& m))
  (if r.length = 8 then cost else 0) - (if m.testBit i.val then 0 else cost)

def balance (r : List Nat) (m : Nat) :=
  ((List.finRange r.length).map (entry r m)).sum

def covered (g : PathRank.Group) (m : Nat) :=
  g.paths.all fun p =>
    (List.finRange g.rows.length).all fun i => m.testBit i.val || p.testBit i.val

def passes (c : Small.Case) (d : SpokeData) : Bool :=
  let g := d.entry.group
  let cuts := siteClauses d ++ gameClauses g.rows ++ clausesOn programs g.rows
  c.rows == g.rows && (List.range (2^g.rows.length)).all fun m =>
    !(cuts.all (meets m)) || (Small.hit m c.clauses &&
      (!covered g m || decide (12 ≤ balance g.rows m + 23*((g.rows.length : Int) - 8))))

def testAt (i : Nat) :=
  match Small.cases89[i]?,spokeData[i]? with
  | some c,some d => passes c d
  | _,_ => false

end Erdos151.Witness16
