import order67_lean.master.StarUnion20
import order67_lean.pathrank.Pivot

/-! Count contacts lost when passing from the whole remainder to the
union of the minimal failures. At two discarded vertices the internal
edge is charged at most once beyond the actual loss. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q : Host} {R S C : Set67} {x : V}

def diff (R S : Set67) : Set67 := fun i => R i ∧ ¬ S i

theorem part_count (sub : ∀ i, S i → R i) : count S + count (diff R S) = count R := by
  apply Nat.le_antisymm
  · exact count_disjoint_le sub (fun _ h => h.1) (fun _ h g => g.2 h)
  exact count_cover_le fun i h => (Classical.em (S i)).imp_right fun n => ⟨h,n⟩

theorem part_mass (Q : Host) (sub : ∀ i, S i → R i) (D : Set67) :
    mass Q R D = mass Q S D + mass Q (diff R S) D := by
  unfold mass
  rw [← total_add]
  apply total_congr
  intro i
  by_cases si : S i
  · simp [keep,si,sub i si,diff]
  simp [keep,si,diff]

theorem part_cost (Q : Host) (sub : ∀ i, S i → R i) :
    mass Q (diff R S) R ≤ 2 * (edges (cut Q R) - edges (cut Q S)) ∧
    (count (diff R S) = 2 →
      mass Q (diff R S) R ≤ edges (cut Q R) - edges (cut Q S) + 1) := by
  let T := diff R S
  have a := part_mass Q sub R
  have b := part_mass Q sub S
  have c := part_mass Q sub T
  rw [mass_eq, mass_symm Q S R] at a
  rw [mass_eq] at b
  rw [mass_symm Q R T,mass_symm Q S T] at c
  have pos : 0 ≤ mass Q T S := by
    rw [← total_zero]
    exact total_le fun i => by unfold keep; split <;> omega
  refine ⟨by change mass Q T R ≤ _; unfold T at *; omega,?_⟩
  intro t
  have m : mass Q T T ≤ (count T : Int)*1 := by
    rw [← total_keep]
    apply total_le
    intro i
    by_cases h : T i
    · have bound : into Q T i + count (fun y => y = i) ≤ count T :=
        count_disjoint_le (fun _ e => e.1) (fun _ hi => hi.symm ▸ h)
          (fun _ e eq => Q.loopless i (eq ▸ e.2))
      rw [count_singleton] at bound
      change count T = 2 at t
      simp only [keep,if_pos h]
      omega
    simp [keep,h]
  unfold T at *
  omega

theorem contacts (k : K4Free Q) (m : Minimal Q) (d : degree Q x = 9)
    (cs : ∀ i, C i → Q.adj x i) (sub : ∀ i, S i → PathRank.residual Q x i) :
    (count S : Int) * ((count C : Int)-1) ≤ mass Q C S + mass Q S (PathRank.residual Q x) := by
  rw [mass_symm Q C S,← total_keep,mass,mass,← total_add]
  apply total_le
  intro i
  by_cases si : S i
  · have ri := sub i si
    have deg := WitnessCore.minimum_degree k m ri.1
    let B := diff (Q.adj x) C
    have size : count C + count B = 9 := (part_count cs).trans d
    have bd : degree Q i ≤ into Q C i + into Q (PathRank.residual Q x) i + count B := by
      have b : degree Q i ≤ count (fun j => (C j ∧ Q.adj i j) ∨
          (residual Q x j ∧ Q.adj i j)) + count B := by
        apply count_cover_le
        intro j ij
        by_cases cj : C j
        · exact .inl (.inl ⟨cj,ij⟩)
        by_cases xj : Q.adj x j
        · exact .inr ⟨xj,cj⟩
        have ne : j ≠ x := fun eq => ri.2.2 (eq ▸ Q.symm ij)
        exact .inl (.inr ⟨⟨⟨i,Q.symm ij⟩,ne,xj⟩,ij⟩)
      exact Nat.le_trans b (Nat.add_le_add_right (count_cover_le (fun _ h => h)) _)
    simp only [keep,if_pos si]
    omega
  simp [keep,si]

theorem deficit {p M E H w q n : Int} (cases :
    (n = 30 ∧ 5 ≤ p ∧ M ≤ 68 ∧ M+H ≤ 5*p+66) ∨
    (n = 31 ∧ 7 ≤ p ∧ M ≤ 71 ∧ M+H ≤ 5*p+69))
    (q0 : 0 ≤ q) (lo : 65 ≤ E) (le : E ≤ M)
    (few : 4 ≤ w) (price : 4*(n-10-q)-E ≤ 2*w)
    (paid : p*w + q*(p-1) ≤ H + 2*(M-E))
    (two : q = 2 → p*w + q*(p-1) ≤ H + (M-E) + 1) : False := by
  have pos : 0 ≤ w+q-5 := by omega
  rw [Int.mul_sub, Int.mul_one, Int.mul_comm q p] at paid two
  rcases cases with ⟨hn,hp,hm,hh⟩ | ⟨hn,hp,hm,hh⟩
  · have h := Int.mul_le_mul_of_nonneg_right hp pos
    rw [Int.mul_sub p, Int.mul_add p, Int.mul_comm p 5] at h
    omega
  · have h := Int.mul_le_mul_of_nonneg_right hp pos
    rw [Int.mul_sub p, Int.mul_add p, Int.mul_comm p 5] at h
    omega

end Erdos151.Order67.Master.SmallStar
