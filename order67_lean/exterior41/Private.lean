import order67_lean.exterior41.Comparison
import order67_lean.exterior41.Twelve
import order67_lean.exterior41.Arithmetic

/-! The local graph input stops before the contact inequality, degree
refinements, double-counting or any prescription test. -/

namespace Erdos151.Order67.Exterior41
open Reduction

noncomputable def mult (Q : Host) (v : V) (i : Nat) : Int :=
  neighbours Q (fun y => keep (degree Q y = i) 1) v

noncomputable def slot (Q : Host) (v x : V) : Int :=
  min (14 - (degree Q v : Int)) (13 - (degree Q x : Int))

noncomputable def slots (Q : Host) (v : V) := neighbours Q (slot Q v) v
noncomputable def limited (Q : Host) (v : V) :=
  neighbours Q (fun x => min 3 (slot Q v x)) v

def RootCaps (Q : Host) (v : V) : Prop :=
  Caps (degree Q v) (excess Q v) (mult Q v 10) (mult Q v 11) (mult Q v 12)
def AllCaps (Q : Host) : Prop := ∀ v, support Q v → RootCaps Q v

/-- The remaining existence obligation for the private-group proof.
j is the selected count, P and l split the singles, r counts five-mark
anchors and z counts W. The extra test is only requested at (12,2). -/
def PrivateRow (G Q : Host) (Y : Set67) (v : V) : Prop :=
  ∃ j P l r z : Nat, singles G Q Y v = P+l ∧ l ≤ 2*j+r ∧
    (41 : Int)-z = (reached G Q Y v : Int)-j ∧
    (P : Int)+r ≤ slots Q v ∧ Table (degree Q v) z ((P : Int)+r) (limited Q v) ∧
    (degree Q v = 12 → z = 2 → ∃ t : Nat, (P : Int)+r ≤ 12+t ∧
      (11 ≤ t → DoubleTest G Q Y v))

/-- One Y, one colouring, all roots. The comparison may always retain true. -/
def PrivateInput (G Q : Host) : Prop :=
  ∀ (Y : Set67) (c : Paint), (∀ y, Y y → outside Q y) → count Y = 41 →
    ∀ good : Good (inherited G Y) c, ComparisonOK G Y (comparison G Y c good) →
      ∀ v, support Q v → Safe G (Q.adj v) → PrivateRow G Q Y v

theorem mult_nonneg (Q : Host) (v : V) (i : Nat) : 0 ≤ mult Q v i := by
  have h : neighbours Q (fun _ => 0) v ≤ mult Q v i := by
    apply neighbours_le
    intro x _
    unfold keep
    split <;> omega
  rw [neighbours_const,Int.mul_zero] at h
  exact h

theorem slot_general (Q : Host) (v : V) :
    slots Q v ≤ (degree Q v : Int)*(14-(degree Q v : Int)) := by
  rw [← neighbours_const]
  apply neighbours_le
  intro x _
  unfold slot
  omega

theorem three_slots (Q : Host) (v : V) :
    limited Q v ≤ 3*(degree Q v : Int)-mult Q v 11-2*mult Q v 12 := by
  suffices limited Q v + mult Q v 11 + 2 * mult Q v 12 ≤ neighbours Q (fun _ => 3) v by
    rw [neighbours_const] at this
    omega
  unfold limited mult
  rw [← neighbours_mul,← neighbours_add,← neighbours_add]
  apply neighbours_le
  intro x _
  unfold slot keep
  split <;> split <;> omega

theorem four_slots {Q : Host} {v : V} (d : degree Q v = 10) :
    slots Q v ≤ 40 - mult Q v 10 - 2*mult Q v 11 - 3*mult Q v 12 := by
  suffices slots Q v + mult Q v 10 + 2*mult Q v 11 + 3*mult Q v 12 ≤
      neighbours Q (fun _ => 4) v by
    rw [neighbours_const] at this
    omega
  unfold slots mult
  rw [← neighbours_mul,← neighbours_mul,← neighbours_add,← neighbours_add,← neighbours_add]
  apply neighbours_le
  intro x _
  unfold slot keep
  split <;> split <;> split <;> omega

theorem eleven_slots {Q : Host} {v : V} (d : degree Q v = 11) : slots Q v ≤ limited Q v := by
  apply neighbours_le
  intro x _
  unfold slot
  omega

theorem weight_lower {Q : Host} (eight : MinEight Q) (v : V) :
    2*(mult Q v 11 + 2*mult Q v 12) ≤ excess Q v := by
  unfold mult
  rw [← neighbours_mul,← neighbours_add,← neighbours_mul]
  apply neighbours_le
  intro x e
  have := eight x ⟨v,Q.symm e⟩
  rw [incident_weight e]
  unfold keep
  split <;> split <;> omega

variable {G Q : Host}

theorem root_caps (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (eight : MinEight Q) {Y : Set67} (sub : ∀ y, Y y → outside Q y)
    {v : V} (hv : support Q v) (row : PrivateRow G Q Y v) : RootCaps Q v := by
  obtain ⟨j,P,l,r,z,spl,sel,q,sl,tab,special⟩ := row
  have hi := Nat.le_trans (degree_mono (w.1.trans (marked_sub G)) v) (degree_le h4 cap v)
  apply caps_of_table (eight v hv) hi (mult_nonneg ..) (mult_nonneg ..) (weight_lower eight v)
    tab (Int.le_trans sl (slot_general ..)) (three_slots ..)
    (fun d => Int.le_trans sl (four_slots d)) (fun d => Int.le_trans sl (eleven_slots d))
  · intro d hz
    obtain ⟨t,bd,h⟩ := special d hz
    exact double_groups bd h h4 cap w sub d
  · rw [q]
    exact Int.le_trans (clip_lower spl sel (Int.le_refl _)) (capacity h4 cap w sub v)

theorem common_caps (h4 : K4Free G) (cap : Cap G)
    (room : Room G) (w : Witness G Q)
    (small : order Q ≤ 26) (rows : PrivateInput G Q) : AllCaps Q := by
  obtain ⟨Y,sub,n,_,c,good⟩ := exterior h4 cap room w small
  intro v hv
  exact root_caps h4 cap w (minimum h4 w) sub hv
    (rows Y c sub n good (comparison_ok good) v hv (anchor_safe h4 w v))

/-- Double-count Σ s at the actual neighbours. Isolates contribute zero. -/
theorem transport (caps : AllCaps Q) :
    13*(twice Q - 8*(order Q : Int)) ≤ 19*(order Q : Int) := by
  have h : total (fun v => 13 * weight Q v - 19 * keep (support Q v) 1) ≤
      total (fun v => (degree Q v : Int) * weight Q v - excess Q v) := by
    apply total_le
    intro v
    by_cases hv : support Q v
    · have := local_ineq (caps v hv)
      simpa [weight,keep,hv] using this
    · have e : excess Q v = 0 := by
        have no (x) : ¬ Q.adj v x := fun a => hv ⟨x,a⟩
        simp [excess,neighbours,keep,no]
      simp [weight,keep,hv,isolated hv,e]
  unfold excess at h
  rw [total_sub,total_sub,total_mul,total_mul,indicator,sum_weight,balance] at h
  unfold order at *
  omega

theorem edge_bound (caps : AllCaps Q) (small : order Q ≤ 26) : twice Q ≤ 246 := by
  have := transport caps
  omega

end Erdos151.Order67.Exterior41
