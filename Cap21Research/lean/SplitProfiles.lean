import SplitPrices
import Stage177

/-! Independent branch tests on the original degree-eight rows. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Split
open Erdos151.PriceCheck.Paired.Live.Components (units lost boundary)

def splitOver (b : Branch) (r : ℕ) (L : Profile) :=
  ws L fun y => if y.gone then overflow b r y.e else 0

def splitBalance (b : Branch) (r : ℕ) (D : ℤ) (L : Profile) (U : Entries) : ℤ :=
  tally L U (gain b) + (jointSeven L (tags U)).slack2 + splitOver b r L - D*target b r

def jointSplit (b : Branch) (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) : Prop :=
  jointStage n D L U sharp ∧ ∀ r : ℕ, 0 ≤ splitBalance b r D L U

/-- A finite certificate for all natural thresholds. From M = 24
    onwards even discarding every overflow term suffices. -/
def splitChecks (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  0 < D ∧ (∀ t : Fin 24, 0 ≤ splitBalance .few t.val D L U) ∧
    D*target .few 24 ≤ tally L U (gain .few) + (jointSeven L (tags U)).slack2 ∧
    0 ≤ splitBalance .many 11 D L U

theorem splitChecks.all {D : ℤ} {L : Profile} {U : Entries} (h : splitChecks D L U)
    (b : Branch) (r : ℕ) : 0 ≤ splitBalance b r D L U := by
  obtain ⟨pos,few,tail,many⟩ := h
  cases b with
  | many => exact many
  | few =>
    by_cases small : r < 24
    · exact few ⟨r,small⟩
    have le : D*target .few r ≤ D*target .few 24 :=
      mul_le_mul_of_nonneg_left (by simp only [target]; omega) pos.le
    have nn : 0 ≤ splitOver .few r L := by
      unfold splitOver ws
      apply List.sum_nonneg
      intro i hi
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
      apply mul_nonneg (Int.natCast_nonneg _)
      dsimp only
      split
      · unfold overflow
        exact mul_nonneg (by decide) (le_max_left ..)
      · exact le_rfl
    unfold splitBalance
    omega

/-- Size, F, B, twice the misses, O at M = 11 and P. -/
def splitTotals (L : Profile) (U : Entries) :=
  (tally L U units, tally L U lost, tally L U boundary,
    (jointSeven L (tags U)).slack2, overflowSum 11 L,
    ws L fun y => if y.gone then max 0 (y.e-11) else 0)

/-- Numerator comparisons for the few and many branches, independently. -/
def splitTest (D : ℤ) (L : Profile) (U : Entries) (f hi available need : ℤ) : Prop :=
  let (_,lost,b,z,o,p) := splitTotals L U
  lost = f ∧ 44*D + 2*o + z = 2*hi ∧ 2*b + z + 2*p = 2*available ∧ 15*D = need ∧
    splitBalance .few 11 D L U = 2*(hi-f) ∧ splitBalance .many 11 D L U = 2*(available-need)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem splitAudit177 :
    splitTotals Stage177Hosts Stage177Entries = (464,324,164,0,3,0) ∧
    splitTotals StageWide177Hosts StageWide177Entries = (1233,857,467,0,12,0) ∧
    splitTest 12 Stage177Hosts Stage177Entries 324 267 164 180 ∧
    splitTest 32 StageWide177Hosts StageWide177Entries 857 716 467 480 := by
  unfold splitTest
  decide +kernel

theorem splitRejects177 (b : Branch) (sharp : Bool) :
    ¬ jointSplit b 177 12 Stage177Hosts Stage177Entries sharp ∧
    ¬ jointSplit b 177 32 StageWide177Hosts StageWide177Entries sharp := by
  obtain ⟨_,_,a,c⟩ := splitAudit177
  obtain ⟨_,_,_,_,a₁,a₂⟩ := a
  obtain ⟨_,_,_,_,c₁,c₂⟩ := c
  constructor <;> intro h <;> have := h.2 11 <;> cases b <;> omega

#print axioms splitChecks.all
#print axioms splitAudit177
#print axioms splitRejects177
end Erdos151.Cap21.Limit.LiveCell
