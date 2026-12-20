import order67_lean.master.Ordinary29
import order67_lean.master.Upper29

/-! Match the ordinary loss to the three historical price vectors.
Only the initial state needs to meet a price. Children are justified by
the deletion recurrence, with no price or high-count restriction. -/
namespace Erdos151.Order67.Master

def cases29 (e d : Int) : Bool :=
  price29 27 e d (loss29 e d) ||
  (decide (e = 38 ∧ d ≤ 42)) ||
  (decide (e = 40 ∧ d = 40) && price29 30 e d (loss29 e d)) ||
  (decide (e = 50 ∧ d ≤ 52) && price29 29 e d (loss29 e d))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 30000000 in
private theorem match29 :
    (List.range 36).all (fun i => (List.range 191).all fun j =>
      let e := 18 + 2*(i : Int)
      decide ((j : Int) < e ∨ ((e = 18 ∨ e = 28) ∧ (j : Int) ≤ 34)) || cases29 e j) = true := by decide +kernel

private theorem split38 :
    (List.range 12).all (fun i => (List.range 5).all fun j =>
      let t := 27 + (i : Int)
      let d := 38 + (j : Int)
      price29 t 38 d (loss29 38 d) ||
      (step29 loss29 1 t 38 d 48 && price29 t 38 d 48)) = true := by decide +kernel

/-- Either an induction with an applicable price, or a short direct comparison. -/
theorem slices29 {t e d : Int} (small : 27 ≤ t) (big : t ≤ 38)
    (lo : 18 ≤ e) (hi : e ≤ 88) (even : e % 2 = 0) (low : e ≤ d) (up : d ≤ 190)
    (outside : ¬ ((e = 18 ∨ e = 28) ∧ d ≤ 34)) :
    (∃ L, Route29 e d t L ∧ price29 t e d L = true) ∨
    (t ≤ 28 ∧ d ≤ 52 ∧ price29 t e d 48 = true) ∨
    (t = 29 ∧ e = 40 ∧ d = 40 ∧ price29 t e d 46 = true) := by
  have grid := grid_route (by omega) hi even low up big
  have g (p : price29 t e d (loss29 e d) = true) :
      ∃ L, Route29 e d t L ∧ price29 t e d L = true := ⟨_,grid,p⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp match29 ((e-18)/2).toNat
    (List.mem_range.mpr (by omega))) d.toNat (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [show 18+2*((((e-18)/2).toNat : Nat) : Int) = e by omega,
    Int.toNat_of_nonneg (show 0 ≤ d by omega)] at h
  simp only [cases29,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have push {n : Int} (p : price29 n e d (loss29 e d) = true) (u : n ≤ t) :=
    g (price29_mono p u (Int.le_refl _) (Int.le_refl _) (Int.le_refl _))
  rcases h with bad | (((p | ⟨rfl,lim⟩) | ⟨⟨rfl,rfl⟩,p⟩) | ⟨⟨rfl,lim⟩,p⟩)
  · omega
  · exact Or.inl (push p small)
  · have q := List.all_eq_true.mp (List.all_eq_true.mp split38 (t-27).toNat
      (List.mem_range.mpr (by omega))) (d-38).toNat (List.mem_range.mpr (by omega))
    dsimp only at q
    rw [show 27+((t-27).toNat : Int) = t by omega,show 38+((d-38).toNat : Int) = d by omega] at q
    simp only [Bool.or_eq_true,Bool.and_eq_true] at q
    rcases q with a|⟨a,b⟩
    · exact Or.inl (g a)
    · exact Or.inl ⟨48,⟨1,t,d,48,by omega,by omega,by omega,a⟩,b⟩
  · by_cases h : 30 ≤ t
    · exact Or.inl (push p h)
    by_cases w : t ≤ 28
    · exact Or.inr (Or.inl ⟨w,by omega,price29_mono (by decide : price29 27 40 40 48 = true)
        small (by decide) (by decide) (by decide)⟩)
    have eq : t = 29 := by omega
    subst t
    exact Or.inr (Or.inr ⟨rfl,rfl,rfl,by decide⟩)
  · by_cases h : 29 ≤ t
    · exact Or.inl (push p h)
    exact Or.inr (Or.inl ⟨by omega,lim,price29_mono (by decide : price29 27 50 50 48 = true)
      small (by decide) low (by decide)⟩)

end Erdos151.Order67.Master
