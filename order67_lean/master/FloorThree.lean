import order67_lean.master.FloorDefect

/-! At 29 vertices and cap nine, the lowest candidate size forces
a four-cycle of degree-three vertices, or a single five meeting all
four-neighbours of the threes. Both patterns contradict deletion. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical

abbrev Small (F : Host) (P : Set67) := FloorWindow F P 9 29 56 51 core8 core7

variable {F : Host} {P : Set67} {x y z : V}

def lows (F : Host) (P : Set67) (x : V) : Prop := P x ∧ into F P x = 3
def highs (F : Host) (P : Set67) (x : V) : Prop := P x ∧ into F P x = 5

theorem local29 (h : Small F P) (hx : P x) :
    (into F P x = 3 ∧ mass F (link F P x) P ≤ 10) ∨
    (into F P x = 4 ∧ mass F (link F P x) P ≤ 16) ∨
    (into F P x = 5 ∧ mass F (link F P x) P ≤ 21) := by
  have := h.degrees x hx
  have a := h.localBound x hx
  have b := h.two x hx
  have v : into F P x = 2 ∨ into F P x = 3 ∨ into F P x = 4 ∨ into F P x = 5 := by omega
  rcases v with e|e|e|e <;> rw [e] at a
  · change _ + (52 : Int) ≤ _ at a; omega
  · change _ + (46 : Int) ≤ _ at a; omega
  · change _ + (40 : Int) ≤ _ at a; omega
  · change _ + (35 : Int) ≤ _ at a; omega

theorem split29 (h : Small F P) (A : Set67) (sub : ∀ i, A i → P i) :
    mass F A P + (count (fun i => A i ∧ lows F P i) : Int) =
      4 * (count A : Int) + count (fun i => A i ∧ highs F P i) := by
  unfold mass
  rw [Int.mul_comm,←total_keep,←indicator,←indicator,←total_add,←total_add]
  apply total_congr
  intro i
  by_cases hi : A i
  · have a := sub i hi
    rcases local29 h a with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> simp [keep,lows,highs,hi,a,e]
  simp [keep,hi]

theorem local_split (h : Small F P) (x : V) :
    mass F (link F P x) P + (into F (lows F P) x : Int) =
      4 * (into F P x : Int) + into F (highs F P) x := by
  have e (S : Set67) (s : ∀ i, S i → P i) :
      count (fun i => link F P x i ∧ S i) = into F S x :=
    Nat.le_antisymm (count_mono fun _ h => ⟨h.2,h.1.2⟩)
      (count_mono fun i h => ⟨⟨s i h.1,h.2⟩,h.1⟩)
  have a := split29 h (link F P x) (fun _ p => p.1)
  rw [e _ (fun _ p => p.1),e _ (fun _ p => p.1)] at a
  exact a

theorem global_split (h : Small F P) :
    count (lows F P) = 4 + count (highs F P) := by
  have e (S : Set67) (s : ∀ i, S i → P i) :
      count (fun i => P i ∧ S i) = count S :=
    Nat.le_antisymm (count_mono fun _ h => h.2) (count_mono fun i h => ⟨s i h,h⟩)
  have a := split29 h P (fun _ p => p)
  rw [e _ (fun _ p => p.1),e _ (fun _ p => p.1),h.size,h.order] at a
  omega

noncomputable def loss (F : Host) (P : Set67) (i : V) : Int :=
  keep (P i) ((into F P i : Int) * into F P i) - keep (P i) (into F P i : Int) +
  keep (P i) 4 - keep (P i) (mass F (link F P i) P)

theorem budget29 (h : Small F P) : total (loss F P) = 4 := by
  unfold loss
  rw [total_sub,total_add,total_sub,total_keep,squares]
  change _ - mass F P P + (count P : Int) * 4 - _ = 4
  rw [h.order,h.size]
  omega

theorem high_small (h : Small F P) : count (highs F P) ≤ 1 := by
  have le : (count (highs F P) : Int) * 3 ≤ total (loss F P) := by
    rw [←total_keep]
    apply total_le
    intro i
    by_cases p : P i
    · rcases local29 h p with ⟨e,l⟩|⟨e,l⟩|⟨e,l⟩ <;>
        simp [loss,keep,highs,p,e] <;> omega
    simp [loss,keep,highs,p]
  rw [budget29 h] at le
  omega

theorem unique {S : Set67} (small : count S ≤ 1) (a : S x) (b : S y) : x = y := by
  apply Classical.byContradiction
  intro ne
  have t : count (fun i => i = x) < count S :=
    count_lt (fun i e => e.symm ▸ a) b (Ne.symm ne)
  rw [count_singleton] at t
  omega

theorem high_loss (h : Small F P) (i : V) :
    keep (highs F P i) 4 ≤ loss F P i := by
  by_cases p : P i
  · have a : highs F P i → into F (highs F P) i = 0 := by
      intro g
      exact count_empty fun j u => F.loopless i ((unique (high_small h) g u.1).symm ▸ u.2)
    have b := local_split h i
    rcases local29 h p with ⟨e,l⟩|⟨e,l⟩|⟨e,l⟩
    · simp [loss,keep,highs,p,e]; omega
    · simp [loss,keep,highs,p,e]; omega
    · have := a ⟨p,e⟩
      simp [loss,keep,highs,p,e]
      omega
  simp [loss,keep,highs,p]

theorem high_all (h : Small F P) (one : count (highs F P) = 1)
    (hx : P x) (lo : into F P x ≤ 4) :
    mass F (link F P x) P = (into F P x : Int)*into F P x - into F P x + 4 := by
  have a := pointwise_zero
    (f := fun i => loss F P i - keep (highs F P i) 4)
    (fun i => Int.sub_nonneg_of_le (high_loss h i))
    (by rw [total_sub,budget29 h,total_keep,one]; rfl) x
  have nx : ¬ highs F P x := fun k => by have := k.2; omega
  simp only [loss,keep,if_pos hx,if_neg nx] at a
  omega

end Erdos151.Order67.Master.Sparse
