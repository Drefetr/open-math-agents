import order67_lean.private41.Coverage
import order67_lean.private41.Double
import order67_lean.integration.Room30

/-! From one fixed exterior to the first field of Exterior41.Inputs. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41

variable {G Q F : Host} {Y W : Set67} {v : V} {j : Nat}

theorem anchor_room (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (v x : V) (vx : Q.adj v x) :
    into G Y x ≤ 5 := by
  have := available h4 cap w sub x
  have := minimum h4 w x ⟨v,Q.symm vx⟩
  omega

theorem anchor_slots (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (v x : V) (_ : Q.adj v x) :
    min (14 - (count (Q.adj v) : Int)) (into G Y x : Int) ≤ slot Q v x := by
  have := available h4 cap w sub x
  unfold slot degree at *
  omega

theorem packRoot (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) {c : Paint} {good : Good (inherited G Y) c}
    (ok : ComparisonOK G Y (comparison G Y c good)) (safe : Safe G (Q.adj v)) :
    ∃ W j, Packing G (comparison G Y c good) (Q.adj v) Y W j :=
  pack h4 cap ok (compare_sub good) safe (fun x hx y => sub x y ⟨v,Q.symm hx⟩)
    (anchor_room h4 cap w sub v)

/-- The exceptional witness, including the graph test, is available
without any private enumeration. -/
theorem Packing.special (p : Packing G F (Q.adj v) Y W j) (d : degree Q v = 12)
    (z : count W = 2) :
    ∃ t : Nat, bill G (Q.adj v) Y ≤ 12 + (t : Int) ∧ (11 ≤ t → DoubleTest G Q Y v) := by
  obtain ⟨t,b,test⟩ := doubles p.family p.aug d z
  exact ⟨t,Int.le_trans p.groups b,test⟩

theorem Packing.twelveTwo (p : Packing G F (Q.adj v) Y W j)
    (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (n : count Y = 41) (d : degree Q v = 12) (z : count W = 2) :
    count (doubleSet (Q.adj v) (bareGroup G (Q.adj v) Y)) ≤ 10 ∧
    bill G (Q.adj v) Y ≤ 22 ∧ 56 ≤ clipped G Q Y v := by
  obtain ⟨t,bd⟩ := tenDoubles h4 cap w sub p.family p.aug d z
  have b := Int.le_trans p.groups bd
  refine ⟨t,b,?_⟩
  have clip := clip_lower (G := G) (Q := Q) (v := v) (Y := Y) p.split p.half b
  have size : count Y + j = count W + reached G Q Y v := p.size
  dsimp only at clip
  omega

theorem Packing.toRow (p : Packing G F (Q.adj v) Y W j)
    (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (n : count Y = 41)
    (check : Exceptional (degree Q v) (count W) → Checks) :
    PrivateRow G Q Y v := by
  have s := anchor_slots h4 cap w sub v
  refine ⟨j,count (gather (Q.adj v) (bareGroup G (Q.adj v) Y)),
    count (gather (Q.adj v) (markGroup G (Q.adj v) Y)),count (five G (Q.adj v) Y),
    count W,p.split,p.half,?_,(p.prices _ s).1,p.table _ s check,p.special⟩
  have size : count Y + j = count W + reached G Q Y v := p.size
  omega

/-- The top three degrees are independent of the remaining finite tests. -/
theorem upperRow (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (n : count Y = 41)
    {c : Paint} {good : Good (inherited G Y) c}
    (ok : ComparisonOK G Y (comparison G Y c good)) (d : 11 ≤ degree Q v) :
    PrivateRow G Q Y v := by
  obtain ⟨_,_,p⟩ := packRoot h4 cap w sub ok (anchor_safe h4 w v)
  exact p.toRow h4 cap w sub n (by unfold Exceptional; omega)

theorem upperCaps (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (h : 30 ≤ highCount G) (small : order Q ≤ 26)
    (hv : support Q v) (d : 11 ≤ degree Q v) : RootCaps Q v := by
  obtain ⟨_,sub,n,_,_,good⟩ := exterior h4 cap (room_of_30 h4 h) w small
  exact root_caps h4 cap w (minimum h4 w) sub hv
    (upperRow h4 cap w sub n (comparison_ok good) d)

theorem degree12 (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (h : 30 ≤ highCount G) (small : order Q ≤ 26) (v : V) : degree Q v ≤ 12 := by
  by_cases hv : support Q v
  · by_cases d : 11 ≤ degree Q v
    · exact (upperCaps h4 cap w h small hv d).range.2
    · omega
  · rw [isolated hv]; decide

/-- First field of Inputs. Completion and the high count are unnecessary
once a particular exterior, colouring and comparison have been supplied. -/
theorem privateGroups (h4 : K4Free G) (cap : Cap G) (checks : Checks) :
    ∀ Q, Witness G Q → order Q ≤ 26 → PrivateInput G Q := by
  intro Q w _ Y c sub n good ok v _ safe
  obtain ⟨_,_,p⟩ := packRoot h4 cap w sub ok safe
  exact p.toRow h4 cap w sub n (fun _ => checks)

theorem allCaps30 (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (checks : Checks) (w : Witness G Q) (small : order Q ≤ 26) : AllCaps Q :=
  common_caps h4 cap (room_of_30 h4 h) w small (privateGroups h4 cap checks Q w small)

theorem edge123 (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (checks : Checks) (w : Witness G Q) (small : order Q ≤ 26) : edges Q ≤ 123 :=
  at_most_123 (allCaps30 h4 cap h checks w small) small

end Erdos151.Order67.Private41
