import Order67ThirteenHighTwelveMaximumOrbitData

/-! Divide the atlas into independent intervals of maximum-root orbit checks. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def orbitGet (R : Array OrbitRecord) (i : Nat) := R[i]?.getD ⟨#[],[],[]⟩

theorem orbit_block_sound (d start : Nat) (R : Array OrbitRecord)
    (h : (List.range R.size).all (fun j =>
      let r := orbitGet R j
      (r.rows == nineExpectedRows (start+j)) && orbitRecordCheck d r)=true) :
    orbitMaximumInterval d start (start+R.size) := by
  intro k hl hu m hm hd
  let i := k.val-start
  have hi : i<R.size := by dsimp [i]; omega
  have he : start+i=k.val := by dsimp [i]; omega
  let r := orbitGet R i
  have hr := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  change ((r.rows == nineExpectedRows (start+i)) && orbitRecordCheck d r)=true at hr
  rw [he] at hr
  obtain ⟨hrows,hcheck⟩ := Bool.and_eq_true_iff.mp hr
  have hEq : r.rows=nineExpectedRows k := beq_iff_eq.mp hrows
  rw [← hEq] at hm ⊢
  exact orbit_record_sound hcheck hm hd

#print axioms orbit_block_sound
end Erdos151.Order67.RankTwelveSupport
