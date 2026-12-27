import Split177
import SplitDual

/-! The same profile funds each side of the integer disjunction on its
    own. No convex combination of branch assignments is used. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live.Split

/-- At a proposed integer count l, test both ledger inequalities, even
    where the corresponding branch price does not require one of them. -/
def countFeasible (l : ℕ) (D : ℤ) (L : Limit.Profile) (U : Entries) : Prop :=
  D*(10*(l:ℤ)) ≤ Limit.LiveCell.tally L U (gain .many) +
      (Limit.jointSeven L (Limit.LiveCell.tags U)).slack2 + splitOver .many 11 L ∧
  ∀ t : ℕ, D*(-2*(t:ℤ)*l) ≤ Limit.LiveCell.tally L U (gain .few) +
      (Limit.jointSeven L (Limit.LiveCell.tags U)).slack2 + splitOver .few t L

theorem integerCounts177 :
    countFeasible 2 20 Split177Hosts Split177Entries ∧
    countFeasible 3 20 Split177Hosts Split177Entries := by
  have high := splitWitness177.2.all .many 11
  have low := splitWitness177.2.all .few
  simp only [splitBalance,PriceCheck.Paired.Live.Split.target] at high low
  constructor <;> constructor
  · norm_num
    omega
  · intro t
    have := low t
    push_cast
    omega
  · norm_num
    omega
  · intro t
    have := low t
    push_cast
    omega

theorem splitObstruction177 (b : Branch) (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Split.Fits b (problem 177) a w 94 35 (-20) l :=
  splitObstruction a w (L:=Split177Hosts) (U:=Split177Entries) (D:=20)
    (splitBoth177 b w.base.base.base.base.base.base.base.sharp) l

theorem splitFew177 :
    ¬ BranchClosed .few (problem 177) 94 35 (-20) := by
  rintro ⟨a,w,l,fit⟩
  exact splitObstruction177 .few a w l fit

theorem splitMany177 :
    ¬ BranchClosed .many (problem 177) 94 35 (-20) := by
  rintro ⟨a,w,l,fit⟩
  exact splitObstruction177 .many a w l fit

theorem splitRejects177 (d : PriceCheck.Paired.Live.Split.Direction) :
    PriceCheck.Paired.Live.Split.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => splitObstruction177 d.branch _ _ _ (PriceCheck.Paired.Live.Split.sound ok)

theorem splitNotCovered177 : ¬ PriceCheck.Paired.Live.Split.Covered (problem 177) := by
  intro h
  have cell := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact splitFew177 (cell.branch .few)

theorem splitCovered178 : PriceCheck.Paired.Live.Split.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact Or.inl (stageCovered178 s k lo hi m bot top)

#print axioms integerCounts177
#print axioms splitObstruction177
#print axioms splitFew177
#print axioms splitMany177
#print axioms splitRejects177
#print axioms splitNotCovered177
#print axioms splitCovered178
end Erdos151.Cap21.Paired
