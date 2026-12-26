import WitnessOrder.SharpDebits

/-!
# Small cuts in links of order eight

A surviving set has at least two positions. Allow one source
to have two exits, or two such sources when there are no others.
If three or fewer sources suffice, one source forces the entire
complement of that position to survive its selection.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}

open Erdos151.Order67 Erdos151.Order67.PathRank Erdos151.Order67.LowerDensity
open Erdos151.Order67.Master

namespace FourTens

def flexible (r : List ℕ) (z : ℕ) (f : Fin r.length) (pair : Bool) :=
  (List.finRange r.length).all fun i =>
    !(z.testBit i.val) || decide (exits r z i ≤ if pair || i == f then 2 else 1)

def choices (r : List ℕ) (t : ℕ) :=
  (List.range (2^r.length)).filter fun z =>
    decide (2 ≤ bits r.length z) && fits r z t

def allowed (r : List ℕ) (t : ℕ) (f : Fin r.length) :=
  (choices r t).filter fun z => flexible r z f (decide (bits r.length t ≤ 2))

def loose (r : List ℕ) (t : ℕ) (f : Fin r.length) :=
  (List.finRange r.length).all fun i => (allowed r t f).any fun z => !(z.testBit i.val)

def forced (r : List ℕ) (t : ℕ) (f : Fin r.length) :=
  decide (3 ≤ bits r.length t) && (List.finRange r.length).any fun i =>
    t.testBit i.val && (allowed r t f).all fun z =>
      z.testBit i.val || decide (7 ≤ bits r.length z)

def weighted (c : Small.Case) :=
  let r := c.rows
  r.length != 8 || (List.range (2^r.length)).all fun t =>
    decide (4 ≤ bits r.length t) ||
      (List.finRange r.length).all fun f => !loose r t f || forced r t f

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

private theorem line0 : weighted Small.link0 = true := by decide +kernel
private theorem line1 : weighted Small.link1 = true := by decide +kernel
private theorem line2 : weighted Small.link2 = true := by decide +kernel
private theorem line3 : weighted Small.link3 = true := by decide +kernel
private theorem line4 : weighted Small.link4 = true := by decide +kernel
private theorem line5 : weighted Small.link5 = true := by decide +kernel
private theorem line6 : weighted Small.link6 = true := by decide +kernel

theorem weighted_checked : Small.cases89.all weighted = true := by
  change (Small.link0 :: Small.link1 :: Small.link2 :: Small.link3 ::
    Small.link4 :: Small.link5 :: Small.link6 :: Small.cases89.drop 7).all weighted = true
  simp only [List.all_cons,line0,line1,line2,line3,line4,line5,line6,Bool.true_and]
  decide +kernel

end FourTens

end
end Erdos151.GeneralLower.Order27
