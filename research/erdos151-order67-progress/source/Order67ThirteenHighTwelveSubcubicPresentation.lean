import Order67ThirteenHighTwelveNineConeBlocks
import Order67ThirteenHighTwelveSubcubicCandidates

/-! Each rooted subcubic presentation either reaches a certified grade box or contradicts the
floor at the seven-spoke root or at a genuine eight-spoke mark. -/
namespace Erdos151.Order67.RankTwelveProfile
open RankTwelveWord RankTwelveSupport

def SubcubicEligible (outside : Array Nat) (mask : Nat) : Prop :=
  let a := nineDirectRows outside mask
  pop13 mask≤2 ∧ (∀ i : Fin 13, pop13 (row a i)≤3) ∧ (∃ i : Fin 13, 3≤pop13 (row a i)) ∧
    ∀ i j : Fin 13, mask.testBit i=true → mask.testBit j=true → (row a i).testBit j=false

set_option synthInstance.maxSize 1024 in
instance (outside : Array Nat) (mask : Nat) : Decidable (SubcubicEligible outside mask) := by
  unfold SubcubicEligible
  infer_instance

def subcubicMaskMenu := (List.range 512).filter (fun m => decide (pop13 m≤2))

def subcubicTraceReject (outside : Array Nat) (mask pick : Nat) : Bool :=
  let a := nineDirectRows outside mask
  let cap := Array.ofFn (fun i : Fin 13 =>
    let d := pop13 (row a i)
    if (3584 : Nat).testBit i then 8 else min (7+d) (if d<5 then 9 else if d<7 then 10 else 11))
  let c := capsAfter (fun a c => positiveFastRootWindow a c 3584) a (packedSteps 5 pick) cap
  decide (row c 12 < 7+pop13 (row a 12) ∨ row c 9 < 8)

def subcubicMaskRecord (k : Nat) (r : NineConeRecord) : Bool :=
  subcubicMaskMenu.all (fun m => !decide (SubcubicEligible r.rows m) ||
    decide ((k,m) ∈ subcubicGradeRootList) || r.picks.any (fun p => p.1==m)) &&
    r.picks.all (fun p => subcubicTraceReject r.rows p.1 p.2)

def SubcubicInterval (start stop : Nat) : Prop :=
  ∀ k : Fin 1897, start≤k.val → k.val<stop → ∀ m : Fin 512, SubcubicEligible (nineExpectedRows k) m →
    (k.val,m.val) ∈ subcubicGradeRootList ∨ ∃ p, subcubicTraceReject (nineExpectedRows k) m p=true

theorem subcubic_mask_block_sound (start : Nat) (rs : Array NineConeRecord)
    (h : (List.range rs.size).all (fun j =>
      let r := nineGet rs j
      (r.rows == nineExpectedRows (start+j)) && subcubicMaskRecord (start+j) r)=true) :
    SubcubicInterval start (start+rs.size) := by
  intro k hk hEnd m he
  let j := k.val-start
  have hj : j<rs.size := by dsimp [j]; omega
  have hkV : start+j=k.val := by dsimp [j]; omega
  let r := nineGet rs j
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  change ((r.rows == nineExpectedRows (start+j)) && subcubicMaskRecord (start+j) r)=true at hh
  rw [hkV] at hh
  obtain ⟨hRows,hValid⟩ := Bool.and_eq_true_iff.mp hh
  have heq : r.rows=nineExpectedRows k := beq_iff_eq.mp hRows
  obtain ⟨hC,hR⟩ := Bool.and_eq_true_iff.mp hValid
  have hm : m.val ∈ subcubicMaskMenu := List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,decide_eq_true he.1⟩
  have hPick := List.all_eq_true.mp hC m.val hm
  have hEl : SubcubicEligible r.rows m := heq ▸ he
  simp only [decide_eq_true hEl,Bool.not_true,Bool.false_or] at hPick
  rcases Bool.or_eq_true_iff.mp hPick with hin | hp
  · exact Or.inl (of_decide_eq_true hin)
  · obtain ⟨v,hv,hM⟩ := List.any_eq_true.mp hp
    have hr := List.all_eq_true.mp hR v hv
    change subcubicTraceReject r.rows v.1 v.2=true at hr
    rw [heq,beq_iff_eq.mp hM] at hr
    exact Or.inr ⟨v.2,hr⟩

theorem subcubic_interval_join {a b c : Nat} (h : SubcubicInterval a b) (g : SubcubicInterval b c) :
    SubcubicInterval a c := by
  intro k ha hc
  by_cases hb : k.val<b
  · exact h k ha hb
  · exact g k (by omega) hc

#print axioms subcubic_mask_block_sound
#print axioms subcubic_interval_join
end Erdos151.Order67.RankTwelveProfile
