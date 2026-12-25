import Lean

/-! Necessary feasibility for maximum-excess ties in the paid walk. -/
namespace Order85Feasibility

def feasible (q : Nat) (base : Int) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k+1, g, z, n =>
      decide (q+(k+1) ≤ g) ||
        (List.range (min 6 z+1)).any fun e =>
          decide (e ≤ 5 → base+8*((k+1 : Nat) : Int)+(z : Int) ≤
            (n : Int)*e+(5-(e : Int))*g) &&
          feasible q base k (g+14-e) (z-e) (n-1)

theorem feasible_mono {q : Nat} {base : Int} {k g h z n m : Nat}
    (gh : g ≤ h) (nm : n ≤ m) (ok : feasible q base k g z n = true) :
    feasible q base k h z m = true := by
  induction k generalizing g h z n m with
  | zero => rfl
  | succ k ih =>
    simp only [feasible, Bool.or_eq_true, decide_eq_true_eq] at ok ⊢
    rcases ok with skip | witness
    · exact Or.inl (Nat.le_trans skip gh)
    · right
      obtain ⟨e,he,entry⟩ := List.any_eq_true.mp witness
      obtain ⟨charge,tail⟩ := Bool.and_eq_true_iff.mp entry
      refine List.any_eq_true.mpr ⟨e,he,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · apply decide_eq_true
        intro e5
        have old := of_decide_eq_true charge e5
        have dn := Int.mul_nonneg (show 0 ≤ (m : Int)-n by omega) (show 0 ≤ (e : Int) by omega)
        have dg := Int.mul_nonneg (show 0 ≤ 5-(e : Int) by omega) (show 0 ≤ (h : Int)-g by omega)
        rw [Int.sub_mul] at dn
        rw [Int.mul_sub] at dg
        omega
      · exact ih (by omega) (by omega) tail

theorem feasible_step {q : Nat} {base : Int} {k g z n e : Nat}
    (e6 : e ≤ 6) (ez : e ≤ z)
    (energy : e ≤ 5 → base+8*((k+1 : Nat) : Int)+(z : Int) ≤
      (n : Int)*e+(5-(e : Int))*g)
    (tail : feasible q base k (g+14-e) (z-e) (n-1) = true) :
    feasible q base (k+1) g z n = true := by
  simp only [feasible, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr (List.any_eq_true.mpr
    ⟨e,List.mem_range.mpr (by omega),Bool.and_eq_true_iff.mpr ⟨decide_eq_true energy,tail⟩⟩)

end Order85Feasibility
