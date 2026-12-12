import Order67ThirteenHighTwelvePositivePacked
import Order67ThirteenHighTwelveCutEnumeration

/-! Numerical replay of an unmarked high attached to a nine-vertex atlas core and three isolated marks. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def nineConeRows (outside : Array Nat) (mask : Nat) : Array Nat := cutWords 9 outside #[0,0,0,mask]

def nineConeEligible (outside : Array Nat) (mask : Nat) : Bool :=
  decide (5 ≤ pop13 mask) && independent (nineConeRows outside mask) mask

def nineSmallEligible (outside : Array Nat) (mask : Nat) : Bool :=
  decide (5 ≤ pop13 mask) && !anyBelow (fun i => mask.testBit i && decide ((row outside i &&& mask) ≠ 0)) 9

def nineDirectRows (outside : Array Nat) (mask : Nat) : Array Nat :=
  Array.ofFn (fun i : Fin 13 =>
    if i.val < 9 then row outside i.val ||| (if mask.testBit i.val then 4096 else 0)
    else if i.val = 12 then mask else 0)

structure NineConeRecord where
  rows : Array Nat
  picks : List (Nat × Nat)

def nineRecordCovers (r : NineConeRecord) : Bool :=
  (List.range 512).all (fun m => !nineSmallEligible r.rows m || r.picks.any (fun z => z.1 == m))

def nineRecordReplays (r : NineConeRecord) : Bool :=
  r.picks.all (fun z => positiveTraceRejected (nineDirectRows r.rows z.1) 3584 12 (packedSteps 4 z.2))

theorem nine_record_sound (rec : NineConeRecord) (hCover : nineRecordCovers rec = true)
    (hReplay : nineRecordReplays rec = true) {mask : Nat} (hBound : mask < 512)
    (hEl : nineSmallEligible rec.rows mask = true) :
    ∃ trace, positiveTraceRejected (nineDirectRows rec.rows mask) 3584 12 trace = true := by
  have hAt := List.all_eq_true.mp hCover mask (List.mem_range.mpr hBound)
  change (!nineSmallEligible rec.rows mask || rec.picks.any (fun z => z.1 == mask)) = true at hAt
  simp only [hEl,Bool.not_true,Bool.false_or] at hAt
  obtain ⟨⟨m,p⟩,hPair,hEq⟩ := List.any_eq_true.mp hAt
  have he : m = mask := beq_iff_eq.mp hEq
  subst m
  have hh := List.all_eq_true.mp hReplay (mask,p) hPair
  exact ⟨packedSteps 4 p,hh⟩

#print axioms nine_record_sound
end Erdos151.Order67.RankTwelveSupport
