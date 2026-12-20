import order67_lean.master.Plain35

/-! The discarded active neighbours of a pure root are independent.
Thus r discarded neighbours inside an omitted set of size b force
at least b(9-b)+r(r-1) units of excess. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices LowerDensity
open scoped Classical
variable {G Q : Host}

variable {x : V} {hit : Nat}

theorem omitted_hits (f : Facts G) (p : Exterior G) (w : Witness G Q)
    (s : WitnessCore.Supported Q (highExterior G x)) :
    let b : Int := 32 - order Q
    let r : Int := Selection.r G x
    r ≤ b ∧ b*(9-b) + r*(r-1) ≤ exc (J G) - exc Q := by
  let B := fun v => active G v ∧ ¬ support Q v
  let H := fun v => active G v ∧ Reduction.Bare G x v
  have sub (v : V) (h : H v) : B v := ⟨h.1,fun q => (s v q).2.2 h.2.1⟩
  have sz : count B + order Q = 32 := by
    rw [← p.size]
    refine Nat.le_antisymm (count_disjoint_le (fun _ h => h.1)
      (fun _ h => WitnessCore.support_sub_active w h) (fun _ h q => h.2 q)) (count_cover_le ?_)
    intro v a
    by_cases s : support Q v
    · exact .inr s
    exact .inl ⟨a,s⟩
  have charge := crossingCharge (H := J G) (R := J G)
    (fun v ⟨_,e⟩ => minJ f.free v e.2.1) (inside w) (fun _ _ e => e)
  rw [mass_symm] at charge
  dsimp
  rw [show 32 - (order Q : Int) = (count B : Int) by omega,show Selection.r G x = count H by rfl]
  refine ⟨by have := count_mono sub;omega,Int.le_trans ?_ charge⟩
  rw [← total_keep,← total_keep,← total_add]
  apply Exterior41.total_le
  intro v
  by_cases b : B v
  · have adj : into (J G) B v < count B :=
      count_lt (S := fun u => B u ∧ (J G).adj v u) (fun _ h => h.1) b
        (fun h => (J G).loopless _ h.2)
    have split : degree (J G) v ≤ into (J G) B v + into (J G) (support Q) v := by
      apply count_cover_le
      intro u e
      by_cases a : support Q u
      · exact .inr ⟨a,e⟩
      exact .inl ⟨⟨e.2.2,a⟩,e⟩
    have := minJ f.free v b.1
    simp only [keep,if_pos b,if_pos (show complement (support Q) v from b.2)]
    split
    · next hv =>
      have cap : into (J G) B v + count H ≤ count B :=
        count_disjoint_le (fun _ h => h.1) sub
          (fun u e h => hv.2.2 ⟨u,G.symm h.2.1,G.symm e.2.1.1⟩)
      omega
    omega
  have h : ¬ H v := fun t => b (sub v t)
  simp only [keep,if_neg b,if_neg h]
  split <;> omega

set_option maxHeartbeats 900000 in
theorem hit35 (f : Facts G) (p : Exterior G)
    (l : exc (J G) ≤ 26 ∨ 2 ≤ hit) (m : exc (J G) ≤ 34 ∨ 3 ≤ hit)
    (n : exc (J G) ≤ 42 ∨ 4 ≤ hit) (o : exc (J G) ≤ 48 ∨ 5 ≤ hit)
    (t : exc (J G) ≤ 56 ∨ 6 ≤ hit) (pos : 0 < hit) :
    ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) := by
  intro x _ meets
  apply Classical.byContradiction
  intro bad
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  obtain ⟨small,bound⟩ := omitted_hits f p w s
  have lo : 27 ≤ order Q := f.floor Q w
  have level := f.individual Q w
  have even := LowerDensity.even_exc Q
  have level' : 29 ≤ order Q → 20 ≤ exc Q := by
    intro q
    by_contra no
    have := f.rank Q w (by omega) (by omega) (by omega)
    omega
  have orders : order Q = 27 ∨ order Q = 28 ∨ order Q = 29 ∨ order Q = 30 ∨ order Q = 31 := by omega
  have hits : Selection.r G x = 1 ∨ Selection.r G x = 2 ∨ Selection.r G x = 3 ∨
      Selection.r G x = 4 ∨ Selection.r G x = 5 := by omega
  rcases orders with h|h|h|h|h <;> rcases hits with j|j|j|j|j <;>
    rw [h,j] at bound <;> omega

end Erdos151.Order67.Master.Spend35
