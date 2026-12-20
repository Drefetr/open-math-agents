import order67_lean.master.Payment

/-! When a witness must meet the remaining live set, charge the cut
and the excess at the removed vertex separately. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67} {x : V}

theorem live_weight (k : K4Free G) (hx : live G P x) :
    weight (inherited G (live G P)) x = (into (marked G) (live G P) x : Int) - 8 := by
  have s := WitnessCore.support_iff_degree_pos.mpr
    (Nat.lt_of_lt_of_le (by decide : 0 < 8) (WitnessCore.live_degree k hx))
  have eq : degree (inherited G (live G P)) x = into (marked G) (live G P) x :=
    Nat.le_antisymm (count_mono fun _ e => ⟨e.2.2,e.1⟩)
      (count_mono fun _ e => ⟨e.2,hx,e.1⟩)
  simp [weight,keep,s,eq]

theorem energy_live (k : K4Free G) :
    energy G P = Exterior41.total (fun v => keep (live G P v)
      ((into (marked G) (live G P) v : Int) - 8)) := by
  rw [energy,exc,← sum_weight]
  apply total_congr
  intro v
  by_cases h : live G P v
  · rw [live_weight k h]
    simp [keep,h]
  have no : ¬ support (inherited G (live G P)) v := fun ⟨_,e⟩ => h e.2.1
  simp [keep,weight,h,no,isolated no]

theorem energy_pay (k : K4Free G) (fl : WitnessCore.OrderFloor G 27)
    (small : supportSize G ≤ 43) (hx : live G P x)
    (bad : ¬ Colourable (inherited G (erase P x))) :
    energy G (erase P x) + 8 + ((into (marked G) (live G P) x : Int) - 8) ≤ energy G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have lo : 27 ≤ count (live G (erase P x)) :=
    Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s))
  have hi : count (live G P) ≤ supportSize G :=
    count_mono (fun _ ⟨_,v,_,e⟩ => WitnessCore.support_sub_active v e)
  have drop := live_drop (P := P) (P' := erase P x) k fl
    (fun _ e => e.1) (shrink hx) (by omega)
  refine Int.le_trans (Int.add_le_add_left ?_ _) drop
  rw [← live_weight k hx]
  let R := inherited G (live G P)
  let S := live G (erase P x)
  have single := total_keep (fun i => i = x) (weight R x)
  rw [count_singleton,Int.natCast_one,Int.one_mul] at single
  change weight R x ≤ lost R S
  rw [← single]
  apply Exterior41.total_le
  intro v
  by_cases h : v = x
  · subst v
    have out : ¬ S x := fun a => (WitnessCore.live_subset a).2 rfl
    simp [keep,out]
  by_cases a : support R v
  · have d : 8 ≤ degree R v :=
      WitnessCore.live_degree k (show live G P v by obtain ⟨_,e⟩ := a; exact e.2.1)
    by_cases t : S v <;> simp [keep,weight,a,h,t] <;> omega
  simp [keep,weight,a,h,isolated a]

end Erdos151.Order67.Master
