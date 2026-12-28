import ImmediateLoss
import SixthInterval

/-! A linear fee for each choice of cardinality. Subtract a whole
    copy for each earlier root, including repeated states. -/
namespace Erdos151.Cap21.Limit.ImmediateFee
open Erdos151.Adaptive.Immediate Erdos151.Adaptive.Trial
open Erdos151.PriceCheck.Paired.Live.Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open LiveCell Spectrum

def charge (h : ℤ) (j ell : ℕ) (x : CutRow) :=
  max 0 (need (initial x) h - j + ell)

def due (h : ℤ) (j ell : ℕ) (y : Sample) :=
  if y.gone then charge h j ell y.x else 0

def bill (D : ℤ) (L : Profile) (U : Entries) (prev : List State) (h : ℤ) (ell : ℕ) : ℤ :=
  let j := prev.length
  let capacities := (prev.map capacity).insertionSort (· ≤ ·)
  let credit := ((capacities.take ell).sum +
    (prev.map fun s => charge h j ell s.x).sum)
  2*ws L (due h j ell) - (jointSeven L (tags U)).slack2 - 2*D*credit

def test (D : ℤ) (L : Profile) (U : Entries) (prev : List State) (h : ℤ) : Bool :=
  (List.range (prev.length+1)).all fun ell => decide (bill D L U prev h ell ≤ 0)

def prefixTests (D : ℤ) (L : Profile) (U : Entries) (xs : List State) (next : ℤ) : Bool :=
  (List.range (xs.length+1)).all fun j =>
    test D L U (xs.take j) ((xs[j]?.map State.score).getD next)

theorem test_iff {D L U xs h} :
    test D L U xs h ↔ ∀ ell ≤ xs.length, bill D L U xs h ell ≤ 0 := by
  simp only [test,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq]

theorem bill_add (D E : ℤ) (L R : Profile) (U V : Entries) (xs : List State) (h : ℤ) (ell : ℕ) :
    bill (D+E) (L++R) (join L U V) xs h ell = bill D L U xs h ell + bill E R V xs h ell := by
  simp only [bill,slack_sum,sum_append]
  ring

/-- The diagnostic after the first root, at the archived second height
    30 (shifted height 4). No root capacity can be used twice at a row. -/
def excess (D : ℤ) (L : Profile) (U : Entries) (z : State) : ℤ := bill D L U [z] 30 0

theorem rejected {D L U z} (bad : 0 < excess D L U z) : test D L U [z] 30 = false :=
  Bool.eq_false_iff.mpr fun ok => not_le_of_gt bad (test_iff.mp ok 0 (Nat.zero_le _))

theorem inherited {D E L R U V z} (a : 0 < excess D L U z) (b : 0 < excess E R V z) :
    0 < excess (D+E) (L++R) (join L U V) z := by
  rw [excess,bill_add]
  exact add_pos a b

#print axioms test_iff
#print axioms bill_add
#print axioms rejected
#print axioms inherited
end Erdos151.Cap21.Limit.ImmediateFee
