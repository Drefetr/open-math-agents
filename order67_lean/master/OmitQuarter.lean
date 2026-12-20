import order67_lean.master.OmitPairCount
import order67_lean.master.Quarter

/-! Restrict to a set of exactly as many candidates as the edge surplus.
The number of conflicts is at most the original number of triangles. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Omit
open private retain trim_omissions retain_count internal_mass from order67_lean.master.Omit
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {G : Host} {S : Set67} {c : Paint}

theorem omit_quarter_of_29
    (k : K4Free G) (good : Good (inherited G S) c)
    (e : edges (inherited G S) ≤ 134)
    (mid : 29 = edges (inherited G S) - triangles (inherited G S) → edges (inherited G S) ≤ 125) :
    ∃ D : Host, Trim.Valid G S D c ∧
      edges (inherited G S) - triangles (inherited G S) ≤ 2*(mass (marked G) S S - mass D S S) := by
  let Q := inherited G S
  have free : K4Free Q := k.mono fun _ _ e => e.1.1
  have gain : ∃ A : Finset Edge, A ⊆ eligible Q c ∧ edges Q - triangles Q ≤ 4*(A.card : Int) ∧
      ∀ x ∈ A, ∀ y ∈ A, ¬ conflict Q x y := by
    by_cases low : edges Q - triangles Q ≤ 0
    · exact ⟨∅,Finset.empty_subset _,by simp [low],by simp⟩
    have many := eligible_size Q c
    obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq
      (show (edges Q - triangles Q).toNat ≤ (eligible Q c).card by omega)
    have n : (T.card : Int) = edges Q - triangles Q := by omega
    have count := conflict_count (Q := Q) good sub
    have facesEq := face_count Q
    have bound : ((∑ x ∈ T, (T.filter (conflict Q x)).card : Nat) : Int) + 2*T.card ≤
        2*edges Q := by omega
    have tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, conflict Q x y → conflict Q x z → ¬ conflict Q y z :=
      fun _ hx _ hy _ hz => conflict_triangle_free free good (sub hx) (sub hy) (sub hz)
    change edges Q ≤ 134 at e
    change 29 = edges Q - triangles Q → edges Q ≤ 125 at mid
    obtain ⟨A,inc,save,ind⟩ := conflict_quarter_of_29 tri (by omega) (by intro h; omega)
    exact ⟨A,inc.trans sub,by omega,ind⟩
  obtain ⟨A,sub,save,ind⟩ := gain
  refine ⟨retain Q A,trim_omissions good sub ind,?_⟩
  have inc : A ⊆ edgeSet Q := fun _ w => (Finset.mem_sdiff.mp (sub w)).1
  have count := retain_count A inc
  rw [← inherited_mass_eq,internal_mass (inherited G S) S (fun e => e.2),
    internal_mass (retain Q A) S (fun e => e.1.2)]
  unfold Q at *
  omega

theorem omit_quarter (k : K4Free G) (good : Good (inherited G S) c)
    (e : edges (inherited G S) ≤ 134)
    (mid : 29 ≤ edges (inherited G S) - triangles (inherited G S) → edges (inherited G S) ≤ 125)
    (_big : 37 ≤ edges (inherited G S) - triangles (inherited G S) → edges (inherited G S) ≤ 120) :
    ∃ D : Host, Trim.Valid G S D c ∧
      edges (inherited G S) - triangles (inherited G S) ≤ 2*(mass (marked G) S S - mass D S S) :=
  omit_quarter_of_29 k good e (fun h => mid (Int.le_of_eq h))

end Erdos151.Order67.Master
