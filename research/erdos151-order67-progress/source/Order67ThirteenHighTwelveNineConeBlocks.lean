import Order67ThirteenHighTwelveNineConeData
import Order67TriangleFreeAtlasNineWords

/-! Cover intervals of the published order-nine atlas with checked row records and concrete traces. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def nineExpectedRows (k : Nat) : Array Nat :=
  Array.ofFn (fun i : Fin 9 => (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 =>
    decide (i ≠ j) && (atlasNineTargetWord k).testBit (9*min i.val j.val + max i.val j.val)))).toNat)

def nineGet (records : Array NineConeRecord) (j : Nat) : NineConeRecord :=
  records[j]?.getD ⟨#[],[]⟩

def nineBlockValid (start : Nat) (records : Array NineConeRecord) : Bool :=
  (List.range records.size).all (fun j =>
    let recd := nineGet records j
    recd.rows == nineExpectedRows (start+j) && nineRecordCovers recd && nineRecordReplays recd)

def NineCovered (first stop : Nat) : Prop :=
  ∀ k, first ≤ k → k < stop → ∀ mask : Fin 512, nineSmallEligible (nineExpectedRows k) mask = true →
    ∃ trace, positiveTraceRejected (nineDirectRows (nineExpectedRows k) mask) 3584 12 trace = true

theorem nine_covered_of_block (start stop : Nat) (records : Array NineConeRecord)
    (hs : stop ≤ start+records.size) (h : nineBlockValid start records = true) : NineCovered start stop := by
  intro k hStart hStop mask hEl
  let j := k-start
  have hj : j < records.size := by dsimp [j]; omega
  have hjk : start+j=k := by dsimp [j]; omega
  let recd := nineGet records j
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  change ((recd.rows == nineExpectedRows (start+j) && nineRecordCovers recd) && nineRecordReplays recd) = true at hh
  rw [hjk] at hh
  obtain ⟨hCov,hReplay⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hEq,hCov⟩ := Bool.and_eq_true_iff.mp hCov
  have he : recd.rows = nineExpectedRows k := beq_iff_eq.mp hEq
  rw [← he] at hEl ⊢
  exact nine_record_sound recd hCov hReplay mask.isLt hEl

theorem nine_covered_join {a b c : Nat} (h1 : NineCovered a b) (h2 : NineCovered b c) : NineCovered a c := by
  intro k ha hc
  by_cases hb : k < b
  · exact h1 k ha hb
  · exact h2 k (by omega) hc

#print axioms nine_covered_of_block
#print axioms nine_covered_join
end Erdos151.Order67.RankTwelveSupport
