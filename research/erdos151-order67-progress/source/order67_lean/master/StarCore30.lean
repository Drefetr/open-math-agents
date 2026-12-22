import order67_lean.master.StarCore20
import order67_lean.master.StarUnion22
import order67_lean.master.StarDefect22
import order67_lean.master.Lower
import Batteries.Tactic.OpenPrivate


/-! At order thirty, five closed starts suffice. At most four edges
can be lost in any failure. The union of the failure supports then
has the same prescription bound as a single failure. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private out_sub from order67_lean.master.StarCore20
variable {G Q : Host} {x : V} {C : Set67}

theorem deficit30 {p M E H w q : Int}
    (hp : 5 ≤ p) (hm : M ≤ 69) (hh : M+H ≤ 5*p+66)
    (q0 : 0 ≤ q) (lo : 65 ≤ E) (le : E ≤ M)
    (few : 4 ≤ w) (price : 4*(20-q)-E ≤ 2*w)
    (paid : p*w + q*(p-1) ≤ H + 2*(M-E))
    (lost : 2*(p*w + q*(p-1)) ≤ 2*H + 2*(M-E) + q*(q-1)) : False := by
  have pos : 0 ≤ w+q-5 := by omega
  have h := Int.mul_le_mul_of_nonneg_right hp pos
  rw [Int.mul_sub p, Int.mul_add p, Int.mul_comm p 5] at h
  rw [Int.mul_sub, Int.mul_one, Int.mul_comm q p] at paid lost
  have cases : q = 1 ∨ q = 2 := by omega
  rcases cases with rfl|rfl <;> omega

theorem many_failed30 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 30) (_e : exc Q = 22)
    (d : degree Q x = 9) (cs : ∀ i, C i → Q.adj x i)
    (fail : ∀ i, C i → ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x i))
    (sz : 5 ≤ count C) (lim : edges (cut Q (PathRank.residual Q x)) ≤ 69)
    (cost : edges (cut Q (PathRank.residual Q x)) +
      mass Q C (PathRank.residual Q x) ≤ 5*(count C : Int)+66)
    (limits : ∀ i, C i → degree Q i ≤ 10)
    (path : ∀ {H : Host} {v y z u : V}, PathCore Q H v y z u → 20 ≤ order H) : False := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have m := w.2
  let R := PathRank.residual Q x
  let S : Set67 := fun y => ∃ v, C v ∧ ∃ K, common Q x v K ∧ support K y
  have sub : ∀ y, S y → R y := by
    rintro y ⟨v,_,K,⟨s,_⟩,z,h⟩
    exact (s h).2.1
  have ksub {v K} (h : C v) (u : common Q x v K) : Sub K (cut Q S) :=
    fun i j ij => ⟨(u.1 ij).1,⟨v,h,K,u,j,ij⟩,⟨v,h,K,u,i,K.symm ij⟩⟩
  have deg : ∀ y, S y → 4 ≤ into Q S y := by
    rintro y ⟨v,h,K,u,s⟩
    rw [← inside_degree (G := Q) (show S y from ⟨v,h,K,u,s⟩)]
    exact Nat.le_trans (four u.2 y s) (degree_mono (ksub h u) y)
  let E := edges (cut Q S)
  have es : E ≤ edges (cut Q R) :=
    le_edges (fun i j ij => ⟨ij.1,sub i ij.2.1,sub j ij.2.2⟩)
  have small : E ≤ 69 := by unfold R at es; omega
  let widthBound := max 4 ((4*(count S : Int)-E+1)/2)
  have root (v : V) (h : C v) : 65 ≤ E ∧ widthBound ≤ (into Q S v : Int) := by
    have e := cs v h
    have tf : NoTriangle (cut Q R) (prescribed Q x v) :=
      fun i j l b c t tri => k v i j l b.1 c.1 t.1 (tri.mono (cut_sub ..))
    obtain ⟨K,u,r⟩ := Failure.minimise_fixed (k.mono (cut_sub Q R))
      ((unrestricted m e).mono (out_sub e)) tf (fail v h)
    have le := ksub h (K := K) ⟨u,r⟩
    have nine : count (prescribed Q x v) ≤ 9 := by
      have b : count (prescribed Q x v) + count (fun i => i = x) ≤ degree Q v :=
        count_disjoint_le (fun _ a => a.1) (fun _ eq => eq.symm ▸ Q.symm e)
          (fun _ b => b.2.1)
      rw [count_singleton] at b
      have := limits v h
      omega
    have p := Failure.prescription a.positions a.stars r.four r.colour r.triangle nine r.bad
    rw [twice_edges] at p
    have paid : edges K ≤ E := le_edges le
    have bound := width22 k m path v (u.trans (out_sub e)) r (fun _ t => t.1) (by omega)
    have z := union_price r le (by omega) (by omega) deg
    have b : count (Failure.inside K (prescribed Q x v)) ≤ into Q S v := by
      apply count_mono
      rintro y ⟨⟨j,hj⟩,t⟩
      exact ⟨(le hj).2.1,t.1⟩
    unfold widthBound
    unfold E at *
    omega
  have pos : ∃ y, C y := Classical.byContradiction fun h =>
    have z := count_empty (S := C) fun y t => h ⟨y,t⟩
    by omega
  obtain ⟨i,hi⟩ := pos
  have lo := (root i hi).1
  have bill : (count C : Int) * widthBound ≤ mass Q C S := by
    rw [← total_keep]
    apply total_le
    intro y
    by_cases cy : C y
    · simpa only [keep,if_pos cy] using (root y cy).2
    simp [keep,cy]
  have rest := part_count sub
  have res := residual_size (show support Q x from ⟨i,cs i hi⟩)
  have lost := part_cost Q sub
  have price := contacts k m d cs (S := diff R S) (fun _ t => t.1)
  have balance := part_mass Q sub C
  rw [mass_symm Q R C, mass_symm Q S C, mass_symm Q (diff R S) C] at balance
  apply deficit30 (p := count C) (M := edges (cut Q R)) (E := E)
    (H := mass Q C R) (w := widthBound) (q := count (diff R S))
    (by omega) lim cost (by omega) lo es (le_max_left ..)
  · have h : (4*(count S : Int)-E+1)/2 ≤ widthBound := le_max_right ..
    unfold R at *
    omega
  · have z := lost.1
    unfold R E at *
    omega
  · have z := part_cost22 Q sub
    unfold R E at *
    omega

end Erdos151.Order67.Master.SmallStar
