import order67_lean.hall27.Base

/-! Private groups in a triangle-free comparison and the six numerical
floors at exterior order 40. The exceptional cells are isolated from the
general size cap and the Ramsey argument. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

/-- The indices are anchors. W consists of unreached and selected positions.
U may use W and the groups indexed by I. -/
structure GroupData (F : Host) (A W : Set67) (B : V → Set67) : Prop where
  triangleFree : ∀ i j k, ¬ Tri F i j k
  separate : ∀ x, A x → ∀ y, B x y → ¬ W y
  unique : ∀ x z, A x → A z → ∀ y, B x y → B z y → x = z
  indep : ∀ x, A x → Independent F (B x)
  size : ∀ x, A x → count (B x) ≤ 5
  extend : ∀ I U : Set67, (∀ x, I x → A x) →
    (∀ y, U y → W y ∨ ∃ x, I x ∧ B x y) → Independent F U →
      count A + count U ≤ 13 + count I

/-- Every empty group gets a unit, even if it has fewer than five marked singles. -/
noncomputable def budget (A : Set67) (B : V → Set67) : Int :=
  total fun x => keep (A x) (max 1 (count (B x) : Int))

/-- Only the cells needed for a 40-position exterior. -/
structure PrivateCaps (d z : Nat) (b : Int) : Prop where
  slots : b ≤ (d : Int) * min 5 (14 - (d : Int))
  eight : d = 8 → z ≤ 17 ∧ (z = 17 → b ≤ 21)
  nine : d = 9 → z ≤ 13 ∧ (z = 13 → b ≤ 23) ∧ (z = 12 → b ≤ 26)
  ten : d = 10 → z ≤ 8 ∧ (z = 8 → b ≤ 27) ∧ (z = 7 → b ≤ 30) ∧ (z = 6 → b ≤ 33)
  eleven : d = 11 → z ≤ 5 ∧ (z = 5 → b ≤ 27) ∧ (z = 4 → b ≤ 30)
  twelve : d = 12 → z ≤ 2
  thirteen : d = 13 → z = 0

/-- Equalities here are numerical witnesses of sharpness for the relaxed
table, not assertions of graph realisability. -/
theorem floor_values :
    (floorAt 8 = 12 * (24 + max 24 (2*24-40))) ∧
    (floorAt 9 = 12 * (29 + max 29 (2*29-30))) ∧
    (floorAt 10 = 12 * (33 + max 33 (2*33-30))) ∧
    (floorAt 11 = 12 * (37 + max 37 (2*37-33))) ∧
    (floorAt 12 = 12 * (38 + max 38 (2*38-24))) ∧
    (floorAt 13 = 12 * (40 + max 40 (2*40-13))) := by decide

theorem floor_bound {d z : Nat} {b q w : Int} (lo : 8 ≤ d) (hi : d ≤ 13)
    (tab : PrivateCaps d z b) (defq : q = 40 - z) (clip : max q (2*q-b) ≤ w) :
    floorAt d ≤ 12 * (q+w) := by
  have sl := tab.slots
  have h : d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · have := tab.eight rfl
    change 576 ≤ _
    omega
  · have := tab.nine rfl
    change 696 ≤ _
    omega
  · have := tab.ten rfl
    change 828 ≤ _
    omega
  · have := tab.eleven rfl
    change 936 ≤ _
    omega
  · have := tab.twelve rfl
    change 1080 ≤ _
    omega
  · have := tab.thirteen rfl
    change 1284 ≤ _
    omega

def SmallAlpha (F : Host) (W : Set67) (r : Nat) : Prop :=
  ∀ U : Set67, (∀ x, U x → W x) → Independent F U → count U ≤ r

variable {F : Host} {A W : Set67} {B : V → Set67}

theorem base_alpha (h : GroupData F A W B) : SmallAlpha F W (13 - count A) := by
  intro U sub ind
  have t := h.extend (fun _ => False) U (fun _ h => h.elim)
    (fun y hy => .inl (sub y hy)) ind
  rw [count_empty (fun _ h => h)] at t
  omega

theorem group_slots (h : GroupData F A W B) (hi : count A ≤ 13) :
    budget A B ≤ (count A : Int)*min 5 (14 - (count A : Int)) := by
  rw [← total_keep]
  apply total_le
  intro x
  by_cases a : A x
  · have := h.size x a
    have t := h.extend (fun i => i = x) (B x) (fun _ e => e.symm ▸ a)
      (fun y hy => .inr ⟨x,rfl,hy⟩) (h.indep x a)
    rw [count_singleton] at t
    simp only [keep,if_pos a]
    omega
  · simp [keep,a]

theorem alpha_zero (a : SmallAlpha F W 0) : count W = 0 := by
  apply count_empty
  intro x wx
  have t := a (fun y => y = x) (fun _ e => e.symm ▸ wx)
    (by rintro _ _ rfl rfl; exact F.loopless _)
  rw [count_singleton] at t
  omega

theorem alpha_step {r n : Nat} (tf : ∀ i j k, ¬ Tri F i j k)
    (prev : ∀ U : Set67, SmallAlpha F U r → count U ≤ n)
    (a : SmallAlpha F W (r+1)) (x : V) (wx : W x) :
    count W ≤ 1 + into F W x + n ∧ into F W x ≤ r+1 := by
  let N := fun y => W y ∧ F.adj x y
  let D := fun y => W y ∧ y ≠ x ∧ ¬ F.adj x y
  have upper : count N ≤ r+1 := a N (fun _ h => h.1)
    (fun i j hi hj e => tf x i j ⟨hi.2,e,F.symm hj.2⟩)
  have nonadj : count D ≤ n := by
    apply prev
    intro U sub ind
    have ext := a (fun i => i = x ∨ U i) (fun i h =>
      h.elim (fun e => e.symm ▸ wx) (fun u => (sub i u).1))
      (by
        rintro i j (rfl|hi) (rfl|hj)
        · exact F.loopless _
        · exact (sub j hj).2.2
        · exact fun e => (sub i hi).2.2 (F.symm e)
        · exact ind i j hi hj)
    have strict := count_lt (S := U) (T := fun i => i = x ∨ U i) (v := x)
      (fun _ h => .inr h) (.inl rfl) (fun u => (sub x u).2.1 rfl)
    exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le strict ext)
  have c := count_cover_le (S := fun i => i = x) (T := fun i => N i ∨ D i) (U := W)
    (fun i hi => (Classical.em (i = x)).imp_right fun ne =>
      (Classical.em (F.adj x i)).imp (fun e => ⟨hi,e⟩) (fun no => ⟨hi,ne,no⟩))
  have t := count_cover_le (S := N) (T := D) (U := fun i => N i ∨ D i) (fun _ h => h)
  rw [count_singleton] at c
  exact ⟨by change count W ≤ 1 + count N + n; omega, upper⟩

theorem alpha_next {r n : Nat} (tf : ∀ i j k, ¬ Tri F i j k)
    (prev : ∀ U : Set67, SmallAlpha F U r → count U ≤ n)
    (W : Set67) (a : SmallAlpha F W (r+1)) : count W ≤ 1 + (r+1) + n := by
  by_cases e : ∃ x, W x
  · obtain ⟨x,wx⟩ := e
    have := alpha_step tf prev a x wx
    omega
  · rw [count_empty (fun i h => e ⟨i,h⟩)]
    omega

theorem alpha_one (tf : ∀ i j k, ¬ Tri F i j k) (W : Set67)
    (a : SmallAlpha F W 1) : count W ≤ 2 :=
  alpha_next (r := 0) (n := 0) tf (fun _ h => Nat.le_of_eq (alpha_zero h)) W a

theorem alpha_two (tf : ∀ i j k, ¬ Tri F i j k) (W : Set67)
    (a : SmallAlpha F W 2) : count W ≤ 5 :=
  alpha_next (r := 1) (n := 2) tf (alpha_one tf) W a

/-- Equality in the elementary recurrence would give nine vertices all
of degree three, contrary to the parity of the degree sum. -/
theorem alpha_three (tf : ∀ i j k, ¬ Tri F i j k) (W : Set67)
    (a : SmallAlpha F W 3) : count W ≤ 8 := by
  have top := alpha_next (r := 2) (n := 5) tf (alpha_two tf) W a
  by_cases eq : count W = 9
  · have t : twice (cut F W) = (count W : Int)*3 := by
      rw [← sum_degree,← total_keep]
      apply total_congr
      intro x
      by_cases wx : W x
      · have := alpha_step (r := 2) (n := 5) tf (alpha_two tf) a x wx
        rw [inside_degree wx]
        simp only [keep,if_pos wx]
        omega
      · have off : degree (cut F W) x = 0 := count_empty (fun _ e => wx e.2.1)
        simp [off,keep,wx]
    rw [twice_edges] at t
    omega
  · omega

theorem alpha_four (tf : ∀ i j k, ¬ Tri F i j k) (W : Set67)
    (a : SmallAlpha F W 4) : count W ≤ 13 :=
  alpha_next (r := 3) (n := 8) tf (alpha_three tf) W a

/-- Exceptional rows of the finite private-group problem. -/
structure GroupTable : Prop where
  eight : ∀ {F A W B}, GroupData F A W B → count A = 8 →
    count W ≤ 17 ∧ (count W = 17 → budget A B ≤ 21)
  nine : ∀ {F A W B}, GroupData F A W B → count A = 9 →
    (count W = 13 → budget A B ≤ 23) ∧ (count W = 12 → budget A B ≤ 26)
  ten : ∀ {F A W B}, GroupData F A W B → count A = 10 →
    (count W = 8 → budget A B ≤ 27) ∧ (count W = 7 → budget A B ≤ 30) ∧
    (count W = 6 → budget A B ≤ 33)
  eleven : ∀ {F A W B}, GroupData F A W B → count A = 11 →
    (count W = 5 → budget A B ≤ 27) ∧ (count W = 4 → budget A B ≤ 30)

theorem private_caps (tab : GroupTable) (h : GroupData F A W B)
    (_lo : 8 ≤ count A) (hi : count A ≤ 13) :
    PrivateCaps (count A) (count W) (budget A B) := by
  have a := base_alpha h
  have tf := h.triangleFree
  refine ⟨group_slots h hi,tab.eight h,?_,?_,?_,?_,?_⟩
  · intro e
    rw [e] at a
    exact ⟨alpha_four tf W a,tab.nine h e⟩
  · intro e
    rw [e] at a
    exact ⟨alpha_three tf W a,tab.ten h e⟩
  · intro e
    rw [e] at a
    exact ⟨alpha_two tf W a,tab.eleven h e⟩
  · intro e
    rw [e] at a
    exact alpha_one tf W a
  · intro e
    rw [e] at a
    exact alpha_zero a

end Erdos151.Order67.LocalHall
