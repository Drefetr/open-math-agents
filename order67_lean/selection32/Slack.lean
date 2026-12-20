import order67_lean.selection32.ChargeBound
import order67_lean.selection32.Counts
import order67_lean.selection32.Range
import order67_lean.comparisonfloors.Tables

/-! Cleared denominators for ExteriorSlack and the pure-degree-thirteen gain.
The comparison argument still has to supply the unused slack on the same six
comparisons at each deletion. All products are in Int. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 ComparisonFloors

noncomputable section

def bareTo (G : Host) (S : Set67) (v : V) :=
  count fun y => S y ∧ Bare G v y

def outerRoot (G : Host) (v : V) : Prop :=
  outside G v ∧ 0 < bareTo G (active G) v ∧ into (marked G) (active G) v = 0

def load (G : Host) (S : Set67) (v : V) : Int :=
  4*(bareTo G S v : Int) + 2*into (marked G) S v

/-- ExteriorSlack J, at K=16 and w=t. -/
def pathJ (G : Host) : Int :=
  total (fun z => (highBare G z : Int) * load G (fives G) z -
    ((bareDegree G z : Int) - bareTo G (active G) z) *
      max 0 (load G (active G) z - 16)) -
  16 * total (fun y => keep (outside G y ∧ ¬ outerRoot G y) (bareDegree G y : Int))

/-- ExteriorSlack B, with both occurrences of the low bare degree. -/
def pathB (G : Host) : Int :=
  total fun z => keep (active G z)
    (let l := (bareDegree G z : Int) - highBare G z
     l * into (marked G) (fives G) z -
     (l - bareTo G (active G) z) * into (marked G) (active G) z)

def feeAt (k : Nat) : Int :=
  4*((strong12[66-k]?.getD 0 : Int) - strong12[65-k]?.getD 0) - 36

private def window (b : Nat) : Nat → Int
  | 0 => feeAt b
  | n+1 => min (window b n) (feeAt (b+n+1))

def fee (d b : Nat) := window b (d-b)

theorem fee_table : (List.range 14).map feeAt =
    [28,24,28,24,28,20,20,20,8,16,12,12,12,8] := by decide +kernel

private theorem fee_minimum (b n : Nat) (h : b+n ≤ 13) :
    8 ≤ window b n ∧ ∀ k, b ≤ k → k ≤ b+n → window b n ≤ feeAt k := by
  have lower (k : Nat) (hk : k ≤ 13) : 8 ≤ feeAt k := by
    have all : ∀ i : Fin 14, 8 ≤ feeAt i.val := by decide +kernel
    exact all ⟨k,by omega⟩
  induction n with
  | zero =>
    rw [window]
    refine ⟨lower _ h, fun k l u => ?_⟩
    rw [show k=b by omega]
    exact Int.le_refl _
  | succ n ih =>
    obtain ⟨l,up⟩ := ih (by omega)
    rw [window]
    have := lower (b+n+1) (by omega)
    refine ⟨by omega, fun k hk ku => ?_⟩
    by_cases e : k = b+n+1
    · rw [e]; omega
    · have := up k hk (by omega)
      omega

theorem fee_bound {b d k : Nat} (h : b ≤ k) (u : k ≤ d) (l : d ≤ 13) :
    8 ≤ fee d b ∧ fee d b ≤ feeAt k := by
  obtain ⟨lo,hi⟩ := fee_minimum b (d-b) (by omega)
  exact ⟨lo, hi k h (by omega)⟩

def rootGain (G : Host) (v : V) : Int :=
  21 * keep (outerRoot G v) (fee (degree G v) (bareDegree G v)) +
  252 * keep (bareDegree G v = 13) 1

/-- The extra six at a pure degree-thirteen vertex costs 6 × 6 × 7 = 252
before multiplication by U. -/
def recovery (G : Host) (n : Nat) : Int :=
  total fun v => rootGain G v * max 0 ((n : Int) - bareTo G (active G) v)

def bareCost (G : Host) : Int :=
  total fun x => keep (fives G x) (5 - (highBare G x : Int))

def bonus (G : Host) (extra : V → Int) : Int :=
  total fun x => keep (fives G x) (extra x)

def slackRequired (G : Host) (extra : V → Int) : Prop :=
  let P := count (fives G)
  recovery G P + max 0 (21*pathJ G + 60*pathB G) + 960*(P : Int) ≤ 7*bonus G extra

def slackGain (G : Host) (n u : Nat) : Int :=
  588*(n : Int)*bareCost G + (u : Int)*recovery G n +
    (n : Int)*(21*pathJ G + 60*pathB G) + 960*(n : Int)*u

end
end Erdos151.Order67.Selection32
