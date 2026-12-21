import order67_lean.master.TenDrop22

/-! On seven light vertices two fully adjacent heavy vertices restrict
the light graph to maximum degree two. When the heavies form an edge,
their common neighbours are independent. -/
namespace Erdos151.Order67.Master.Drop22
open Reduction Exterior41 PathRank
open scoped Classical
open private Eleven.split Eleven.cap Eleven.independentCap Eleven.missing
  from order67_lean.pathrank.Eleven
variable {Q : Host} {L : Set67} {x y : V}

theorem pair7 (diamond : LightDiamond Q) (k : K4Free Q) (pd : PairDegree Q)
    (li : ∀ i, L i → degree Q i = 8) (dx : 9 ≤ degree Q x) (dy : 9 ≤ degree Q y)
    (ne : x ≠ y) (size : count L = 7) :
    let z := Eleven.missing Q L x + Eleven.missing Q L y
    let b := edges (cut Q L)
    (z = 0 → b ≤ 7) ∧ (Q.adj x y → (z ≤ 1 → b ≤ 6) ∧ (z ≤ 2 → b ≤ 10)) := by
  let A := fun i => L i ∧ Q.adj x i ∧ Q.adj y i
  let B := fun i => L i ∧ ¬ A i
  obtain ⟨cnt,eq⟩ := Eleven.split (A := A) (B := B) (P := L) Q (fun _ h => h.1)
    (fun _ h => h.1) (fun _ a b => b.2 a)
    (fun i t => (Classical.em (A i)).imp_right fun u => ⟨t,u⟩)
  have bm : (count B : Int) ≤ Eleven.missing Q L x + Eleven.missing Q L y := by
    unfold Eleven.missing into
    simp only [← indicator]
    rw [← total_sub,← total_sub,← total_add]
    apply total_le
    intro i
    by_cases l : L i <;> by_cases u : Q.adj x i <;> by_cases v : Q.adj y i <;>
      simp [keep,A,B,l,u,v] <;> omega
  dsimp only
  constructor
  · intro z
    have no (i : V) (li : L i) : A i := by
      apply Classical.byContradiction
      intro n
      have le : count (fun j => j = i) ≤ count B :=
        count_mono (fun _ e => e.symm ▸ (show B i from ⟨li,n⟩))
      rw [count_singleton] at le
      omega
    have bd := Eleven.cap Q L L 2 fun i h =>
      Nat.le_trans (count_mono (fun j a =>
        ⟨a.2,(no j a.1).2.1,(no j a.1).2.2,li _ a.1⟩))
        (pd i x y (li i h) dx dy ne (Q.symm (no _ h).2.1) (Q.symm (no _ h).2.2))
    rw [mass_eq,size] at bd
    omega
  intro xy
  have edge (small : count B ≤ 2) :
      edges (cut Q L) ≤ (count A : Int) * count B := by
    apply Eleven.independentCap diamond (fun i h => li i h.1)
      (fun i h => li i h.1) _ (by omega) (by omega) eq
    intro i ai j aj ij
    exact k x y i j xy ai.2.1 aj.2.1 ⟨ai.2.2,ij,Q.symm aj.2.2⟩
  constructor <;> intro z <;> have h := edge (by omega) <;>
    have cases : count B = 0 ∨ count B = 1 ∨ count B = 2 := by omega
  all_goals rcases cases with b|b|b <;> rw [b] at h <;> simp at h <;> omega

theorem triple7 {b x y z e : Int} (lo : 0 ≤ x) (ly : 0 ≤ y) (lz : 0 ≤ z)
    (maxB : b ≤ 12) (low : 0 ≤ e) (high : e ≤ 3)
    (p : x + y = 0 → b ≤ 7) (q : x + z = 0 → b ≤ 7) (r : y + z = 0 → b ≤ 7)
    (first : 1 ≤ e → (x+y ≤ 1 → b ≤ 6) ∧ (x+y ≤ 2 → b ≤ 10))
    (second : 2 ≤ e → (x+z ≤ 1 → b ≤ 6) ∧ (x+z ≤ 2 → b ≤ 10))
    (triangle : e = 3 → 7 ≤ x+y+z) : b + 21 - x - y - z + e ≤ 31 := by
  by_cases edge : 1 ≤ e
  · have ⟨l,h⟩ := first edge
    by_cases two : 2 ≤ e
    · have ⟨u,v⟩ := second two
      omega
    omega
  omega

end Erdos151.Order67.Master.Drop22
