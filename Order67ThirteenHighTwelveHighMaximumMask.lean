import Order67ThirteenHighTwelveMaxSevenRecords

/-! All maximum degrees from four through seven at the three-mark root. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def highMaximumEligible (outside : Array Nat) (m : Nat) : Bool :=
  let d := pop13 m
  decide (4≤d ∧ d≤7) && !anyBelow (fun i =>
    let r := row outside i
    let k := if m.testBit i then r ||| 4096 else r
    decide (d<pop13 k) || (m.testBit i && decide (r &&& m ≠ 0))) 9

def highMaximumInterval (lo hi : Nat) : Prop := ∀ k : Fin 1897, lo≤k.val → k.val<hi →
  ∀ m : Fin 512, highMaximumEligible (nineExpectedRows k) m = true →
    ∃ p, maxRootMarkReplay (nineExpectedRows k) m p = true

def highMaximumRecordCheck (r : NineConeRecord) : Bool :=
  (List.range 512).all (fun m => !highMaximumEligible r.rows m || r.picks.any (fun p => p.1 == m)) &&
    r.picks.all (fun p => maxRootMarkReplay r.rows p.1 p.2)

theorem high_maximum_block_sound (start : Nat) (rs : Array NineConeRecord)
    (h : (List.range rs.size).all (fun j =>
      let r := nineGet rs j
      (r.rows == nineExpectedRows (start+j)) && highMaximumRecordCheck r)=true) :
    highMaximumInterval start (start+rs.size) := by
  intro k hk hEnd m he
  let j := k.val-start
  have hj : j<rs.size := by dsimp [j]; omega
  have hkV : start+j=k.val := by dsimp [j]; omega
  let r := nineGet rs j
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  change ((r.rows == nineExpectedRows (start+j)) && highMaximumRecordCheck r)=true at hh
  rw [hkV] at hh
  obtain ⟨hRows,hValid⟩ := Bool.and_eq_true_iff.mp hh
  have hEq : r.rows=nineExpectedRows k := beq_iff_eq.mp hRows
  obtain ⟨hC,hR⟩ := Bool.and_eq_true_iff.mp hValid
  have hM := List.all_eq_true.mp hC m.val (List.mem_range.mpr m.isLt)
  have hEl : highMaximumEligible r.rows m = true := hEq ▸ he
  simp only [hEl,Bool.not_true,Bool.false_or] at hM
  obtain ⟨v,hv,hTest⟩ := List.any_eq_true.mp hM
  have hOk := List.all_eq_true.mp hR v hv
  change maxRootMarkReplay r.rows v.1 v.2=true at hOk
  rw [hEq,beq_iff_eq.mp hTest] at hOk
  exact ⟨v.2,hOk⟩

theorem high_maximum_interval_join {a b c : Nat} (h : highMaximumInterval a b) (g : highMaximumInterval b c) :
    highMaximumInterval a c := by
  intro k ha hc
  by_cases hb : k.val<b
  · exact h k ha hb
  · exact g k (by omega) hc

#print axioms high_maximum_block_sound
#print axioms high_maximum_interval_join
end Erdos151.Order67.RankTwelveSupport
