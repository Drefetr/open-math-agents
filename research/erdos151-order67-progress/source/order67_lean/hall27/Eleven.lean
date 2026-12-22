import order67_lean.hall27.Charge

/-! Charges for one group, including the private bounds at eleven anchors.
Count missed and singly covered positions of W separately. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {F : Host} {A W : Set67} {B : V → Set67} {x : V}

/-- Adjoin a subset of one group to independent non-neighbours in W. -/
theorem one_group (h : GroupData F A W B) (ax : A x) {C U : Set67}
    (sub : ∀ b, C b → B x b) (inside : ∀ y, U y → W y)
    (ind : Independent F U) (avoid : ∀ b y, C b → U y → ¬ F.adj b y) :
    count A + count C + count U ≤ 14 := by
  let R := fun i => C i ∨ U i
  have sep := count_disjoint_le (S := C) (T := U) (U := R)
    (fun _ a => .inl a) (fun _ a => .inr a)
    (fun i a b => h.separate x ax i (sub i a) (inside i b))
  have hi := h.extend (fun i => i = x) R (fun _ e => e.symm ▸ ax)
    (fun i a => a.elim (fun c => .inr ⟨x,rfl,sub i c⟩) (fun u => .inl (inside i u)))
    (by
      rintro i j (a|a) (b|b)
      · exact h.indep x ax i j (sub i a) (sub j b)
      · exact avoid i j a b
      · exact fun e => avoid j i b a (F.symm e)
      · exact ind i j a b)
  rw [count_singleton] at hi
  omega

def missed (F : Host) (W C : Set67) (y : V) : Prop :=
  W y ∧ ∀ b, C b → ¬ F.adj b y

theorem missed_alpha (h : GroupData F A W B) (ax : A x) {C : Set67}
    (sub : ∀ b, C b → B x b) :
    SmallAlpha F (missed F W C) (14 - (count A + count C)) := by
  intro U u ind
  have := one_group h ax sub (fun i e => (u i e).1) ind (fun b y c v => (u y v).2 b c)
  omega

/-- Each member b of one group sees at most 15−d−r positions of W
which see no other member. They are independent in its neighbourhood
and adjoin all r−1 remaining members. -/
theorem single_group_charge (h : GroupData F A W B) (ax : A x) {q : Nat}
    (miss : count (missed F W (B x)) ≤ q) :
    (count W : Int) - q - (count (B x) : Int) * (15 - (count A : Int) - count (B x)) ≤
      total (fun y => keep (W y) (max 0 ((into F (B x) y : Int) - 1))) := by
  let C := B x
  let P := fun b y => W y ∧ F.adj y b ∧ into F C y = 1
  have uniq (b c) (hb : C b) (hc : C c) (y) (a : P b y) (e : F.adj y c) : b = c :=
    one (A := fun z => C z ∧ F.adj y z) (Nat.le_of_eq a.2.2) ⟨hb,a.2.1⟩ ⟨hc,e⟩
  have bound : (count (inFibres C P) : Int) ≤
      (count C : Int) * (15 - (count A : Int) - count C) := by
    rw [← sum_fibres C P (fun b c hb hc y a d => uniq b c hb hc y a d.2.1),← total_keep]
    apply total_le
    intro b
    by_cases bc : C b
    · let D := fun i => C i ∧ i ≠ b
      have cover := count_cover_le (U := C) (S := D) (T := fun i => i = b)
        (fun i ci => (Classical.em (i = b)).symm.imp_left (fun ne => ⟨ci,ne⟩))
      rw [count_singleton] at cover
      have t := one_group (C := D) (U := P b) h ax (fun _ a => a.1) (fun _ a => a.1)
        (fun i j a d e => h.triangleFree b i j ⟨F.symm a.2.1,e,d.2.1⟩)
        (fun c y d a e => d.2 (uniq b c bc d.1 y a (F.symm e)).symm)
      simp only [keep,if_pos bc]
      omega
    · simp [keep,bc]
  have loss : (count W : Int) - count (missed F W C) - count (inFibres C P) ≤
      total (fun y => keep (W y) (max 0 ((into F C y : Int) - 1))) := by
    rw [← indicator,← indicator,← indicator,← total_sub,← total_sub]
    apply total_le
    intro y
    by_cases wy : W y
    · by_cases meet : ∃ b, C b ∧ F.adj y b
      · obtain ⟨b,bc,e⟩ := meet
        have pos : count (fun i => i = b) ≤ into F C y :=
          count_mono (fun _ eq => eq.symm ▸ And.intro bc e)
        rw [count_singleton] at pos
        by_cases single : into F C y = 1
        · have a : inFibres C P y := ⟨b,bc,wy,e,single⟩
          simp only [keep,if_pos wy,if_pos a]
          split <;> omega
        · simp only [keep,if_pos wy]
          split <;> split <;> omega
      · have a : missed F W C y := ⟨wy,fun b bc e => meet ⟨b,bc,F.symm e⟩⟩
        simp only [keep,if_pos wy,if_pos a]
        split <;> omega
    · simp only [keep,if_neg wy]
      split <;> split <;> omega
  change count (missed F W C) ≤ q at miss
  change (count W : Int) - q - (count C : Int) * (15 - (count A : Int) - count C) ≤
    total (fun y => keep (W y) (max 0 ((into F C y : Int) - 1)))
  omega

theorem full_group_charge (h : GroupData F A W B) (ax : A x)
    (full : count A + count (B x) = 14) :
    (count W : Int) - count (B x) ≤
      total (fun y => keep (W y) (max 0 ((into F (B x) y : Int) - 1))) := by
  have miss := missed_alpha h ax (C := B x) (fun _ b => b)
  rw [full] at miss
  have t := single_group_charge h ax (q := 0) (Nat.le_of_eq (alpha_zero miss))
  rw [show 15 - (count A : Int) - count (B x) = 1 by omega,Int.mul_one] at t
  omega

/-- Sum the minimum degree forced by the Ramsey bound on non-neighbours. -/
theorem degree_sum_lower {r n : Nat} (tf : ∀ i j k, ¬ Tri F i j k)
    (prev : ∀ U : Set67, SmallAlpha F U r → count U ≤ n)
    (a : SmallAlpha F W (r+1)) :
    (count W : Int) * ((count W : Int) - 1 - n) ≤ twice (cut F W) := by
  rw [← sum_degree,← total_keep]
  apply total_le
  intro y
  by_cases wy : W y
  · have := alpha_step tf prev a y wy
    rw [inside_degree wy]
    simp only [keep,if_pos wy]
    omega
  · simp [keep,wy]

theorem eleven_cap (h : GroupData F A W B) (d : count A = 11) :
    (count W = 5 → budget A B ≤ 22) ∧ (count W = 4 → budget A B ≤ 26) := by
  have a := base_alpha h
  rw [d] at a
  have deg := degree_sum_lower (r := 1) h.triangleFree (alpha_one h.triangleFree) a
  have cap (lo : 4 ≤ count W) := budget_charge h (by
    intro x ax
    have bound := h.extend (fun i => i = x) (B x) (fun _ e => e.symm ▸ ax)
      (fun y b => .inr ⟨x,rfl,b⟩) (h.indep x ax)
    rw [count_singleton] at bound
    by_cases full : count A + count (B x) = 14
    · have := full_group_charge h ax full
      omega
    · have nonneg : 0 ≤ total (fun y => keep (W y) (max 0 ((into F (B x) y : Int) - 1))) := by
        apply Int.le_trans (Int.le_of_eq total_zero.symm)
        apply total_le
        intro y
        unfold keep
        split <;> omega
      omega)
  constructor <;> intro z <;> have b := cap (by omega) <;>
    rw [d,z] at b <;> rw [z] at deg <;> omega

theorem eleven (h : GroupData F A W B) (d : count A = 11) :
    (count W = 5 → budget A B ≤ 27) ∧ (count W = 4 → budget A B ≤ 30) :=
  ⟨fun w => Int.le_trans ((eleven_cap h d).1 w) (by decide),
   fun w => Int.le_trans ((eleven_cap h d).2 w) (by decide)⟩

end Erdos151.Order67.LocalHall
