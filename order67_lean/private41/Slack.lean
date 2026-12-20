import order67_lean.private41.Edge123

/-! Retain the guaranteed slack at degrees eight, eleven and twelve.
This sharpens the boundary M = 123 independently of the open tests. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41

variable {G Q : Host} {v : V} {Y : Set67}

noncomputable def population (Q : Host) (d : Nat) : Nat :=
  count fun x => degree Q x = d

private theorem priceSlack (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (n : count Y = 41)
    {c : Paint} {good : Good (inherited G Y) c}
    (ok : ComparisonOK G Y (comparison G Y c good)) (v : V) :
    12 * weight Q v - keep (support Q v) 18 + keep (degree Q v = 8) 2 +
        keep (degree Q v = 11) 3 + keep (degree Q v = 12) 14 ≤
      (degree Q v : Int) * weight Q v - excess Q v := by
  by_cases hv : support Q v
  · have base := (prices h4 cap w sub n ok hv).2 noFive
    by_cases d : degree Q v = 8
    · obtain ⟨W,_,p⟩ := packRoot h4 cap w sub ok (anchor_safe h4 w v)
      have z := (baseLimits p.family).1 d
      have top := capacity h4 cap w sub v
      have low := p.coverage n
      rw [d] at top
      simp only [keep,weight,hv,d,if_true]
      simp
      omega
    by_cases u : 11 ≤ degree Q v
    · have hi := root_caps h4 cap w (minimum h4 w) sub hv (upperRow h4 cap w sub n ok u)
      have bound := hi.range
      rcases (show degree Q v = 11 ∨ degree Q v = 12 by omega) with e|e
      · have := (hi.eleven e).1
        simp [weight,keep,hv,e]
        omega
      · have := hi.twelve e
        simp [weight,keep,hv,e]
        omega
    · have ne : degree Q v ≠ 11 := by omega
      have ne' : degree Q v ≠ 12 := by omega
      simpa [keep,hv,d,ne,ne'] using base
  · have off (x) : ¬ Q.adj v x := fun e => hv ⟨x,e⟩
    simp [excess,neighbours,weight,keep,off,hv,isolated hv]

theorem populationBound (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (w : Witness G Q) (small : order Q ≤ 26) :
    24 * edges Q + 2 * population Q 8 + 3 * population Q 11 + 14 * population Q 12 ≤
      114 * (order Q : Int) := by
  obtain ⟨_,sub,n,_,_,good⟩ := exterior h4 cap (room_of_30 h4 h) w small
  have b := total_le (priceSlack h4 cap w sub n (comparison_ok good))
  unfold excess at b
  rw [total_add,total_add,total_add,total_sub,total_mul,total_keep,total_keep,total_keep,
    total_keep,total_sub,sum_weight,balance,twice_edges] at b
  change 12 * (2 * edges Q - 8 * (order Q : Int)) - (order Q : Int) * 18 +
    (population Q 8 : Int) * 2 + (population Q 11 : Int) * 3 + (population Q 12 : Int) * 14 ≤ _ at b
  omega

theorem boundary123 (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (w : Witness G Q) (small : order Q ≤ 26) (large : 123 ≤ edges Q) :
    order Q = 26 ∧ edges Q = 123 ∧ 2 * population Q 8 + 3 * population Q 11 ≤ 12 ∧
      ∀ v, degree Q v ≤ 11 := by
  have b := populationBound h4 cap h w small
  refine ⟨by omega,by omega,by omega,?_⟩
  intro v
  have := degree12 h4 cap w h small v
  by_cases e : degree Q v = 12
  · have lo : count (fun y => y = v) ≤ population Q 12 :=
      count_mono fun _ eq => eq.symm ▸ e
    rw [count_singleton] at lo
    omega
  · omega

end Erdos151.Order67.Private41
