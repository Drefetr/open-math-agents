import Order67ThirteenHighTwelveNineConeBlocks

namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def SevenEligible (outside : Array Nat) (mask : Nat) : Prop :=
  pop13 mask=7 ∧ (∀ i : Fin 13, pop13 (row (nineDirectRows outside mask) i)≤7) ∧
    ∀ i j : Fin 13, mask.testBit i=true → mask.testBit j=true →
      (row (nineDirectRows outside mask) i).testBit j=false

set_option synthInstance.maxSize 1024 in
instance (outside : Array Nat) (mask : Nat) : Decidable (SevenEligible outside mask) := by
  unfold SevenEligible; infer_instance

def sevenMasks := (List.range 512).filter (fun m => pop13 m == 7)

def maxRootMarkReplay (outside : Array Nat) (mask pick : Nat) : Bool :=
  let a := nineDirectRows outside mask
  let marks : Nat := 3584
  let init := Array.ofFn (fun i : Fin 13 =>
    let d := pop13 (row a i)
    if marks.testBit i then 8 else min (7+d) (if d<5 then 9 else if d<7 then 10 else 11))
  let c := capsAfter (fun a c => positiveFastRootWindow a c marks) a (packedSteps 10 pick) init
  decide (row c 9 < 8)

def sevenMaskRecord (r : NineConeRecord) : Bool :=
  sevenMasks.all (fun m => !decide (SevenEligible r.rows m) || r.picks.any (fun v => v.1 == m)) &&
  r.picks.all (fun v => maxRootMarkReplay r.rows v.1 v.2)

def SevenMaskInterval (a b : Nat) : Prop := ∀ k : Fin 1897, a≤k.val → k.val<b →
  ∀ m : Fin 512, SevenEligible (nineExpectedRows k) m →
    ∃ p, maxRootMarkReplay (nineExpectedRows k) m p=true

theorem seven_mask_block_sound (start : Nat) (rs : Array NineConeRecord)
    (h : (List.range rs.size).all (fun j =>
      let r := nineGet rs j
      (r.rows == nineExpectedRows (start+j)) && sevenMaskRecord r)=true) :
    SevenMaskInterval start (start+rs.size) := by
  intro k hk hEnd m he
  let j := k.val-start
  have hj : j<rs.size := by dsimp [j]; omega
  have hkV : start+j=k.val := by dsimp [j]; omega
  let r := nineGet rs j
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  change ((r.rows == nineExpectedRows (start+j)) && sevenMaskRecord r)=true at hh
  rw [hkV] at hh
  obtain ⟨hRows,hValid⟩ := Bool.and_eq_true_iff.mp hh
  have hEq : r.rows=nineExpectedRows k := beq_iff_eq.mp hRows
  obtain ⟨hC,hR⟩ := Bool.and_eq_true_iff.mp hValid
  have hm : m.val ∈ sevenMasks := List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,beq_iff_eq.mpr he.1⟩
  have hPick := List.all_eq_true.mp hC m.val hm
  have hEl : SevenEligible r.rows m := hEq ▸ he
  simp only [decide_eq_true hEl,Bool.not_true,Bool.false_or] at hPick
  obtain ⟨v,hv,hM⟩ := List.any_eq_true.mp hPick
  have hr := List.all_eq_true.mp hR v hv
  change maxRootMarkReplay r.rows v.1 v.2=true at hr
  rw [hEq,beq_iff_eq.mp hM] at hr
  exact ⟨v.2,hr⟩

theorem seven_mask_interval_join {a b c : Nat} (h : SevenMaskInterval a b) (g : SevenMaskInterval b c) :
    SevenMaskInterval a c := by
  intro k ha hc
  by_cases hb : k.val<b
  · exact h k ha hb
  · exact g k (by omega) hc

#print axioms seven_mask_block_sound
#print axioms seven_mask_interval_join
end Erdos151.Order67.RankTwelveSupport
