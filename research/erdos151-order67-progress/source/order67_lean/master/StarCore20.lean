import order67_lean.master.StarDefect20
import order67_lean.master.StarWidth20

/-! Keep the same remainder for every start. No deletion outside a single
prescription is assumed to preserve failure for another prescription. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q : Host} {x : V} {C : Set67}

def common (Q : Host) (x : V) (v : V) (K : Host) : Prop :=
  Sub K (cut Q (PathRank.residual Q x)) ∧ Failure.Critical K (prescribed Q x v)

private theorem out_sub {v : V} (e : Q.adj x v) : Sub (cut Q (PathRank.residual Q x)) (minus Q v) :=
  fun _ _ h => ⟨h.1,fun a => h.2.1.2.2 (a.symm ▸ e),fun a => h.2.2.2.2 (a.symm ▸ e)⟩

theorem many_failed (a : Local) (k : K4Free Q) (m : Minimal Q) (top : ∀ i, degree Q i ≤ 10)
    (d : degree Q x = 9) (cs : ∀ i, C i → Q.adj x i)
    (fail : ∀ i, C i → ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x i))
    (cases :
      (order Q = 30 ∧ 5 ≤ count C ∧ edges (cut Q (PathRank.residual Q x)) ≤ 68 ∧
        edges (cut Q (PathRank.residual Q x)) + mass Q C (PathRank.residual Q x) ≤ 5*(count C : Int)+66) ∨
      (order Q = 31 ∧ 7 ≤ count C ∧ edges (cut Q (PathRank.residual Q x)) ≤ 71 ∧
        edges (cut Q (PathRank.residual Q x)) + mass Q C (PathRank.residual Q x) ≤ 5*(count C : Int)+69)) :
    False := by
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
  have small : E ≤ 71 := by unfold R at es; omega
  let w := max 4 ((4*(count S : Int)-E+1)/2)
  have root (v : V) (h : C v) : 65 ≤ E ∧ w ≤ (into Q S v : Int) := by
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
      have := top v
      omega
    have p := Failure.prescription a.positions a.stars r.four r.colour r.triangle nine r.bad
    rw [twice_edges] at p
    have paid : edges K ≤ E := le_edges le
    have bound := width a k m top v (u.trans (out_sub e)) r (fun _ t => t.1) (by omega)
    have z := union_price r le (by omega) small deg
    have b : count (Failure.inside K (prescribed Q x v)) ≤ into Q S v := by
      apply count_mono
      rintro y ⟨⟨j,hj⟩,t⟩
      exact ⟨(le hj).2.1,t.1⟩
    unfold w
    unfold E at *
    omega
  have pos : ∃ y, C y := Classical.byContradiction fun h =>
    have z := count_empty (S := C) fun y t => h ⟨y,t⟩
    by omega
  obtain ⟨i,hi⟩ := pos
  have lo := (root i hi).1
  have bill : (count C : Int) * w ≤ mass Q C S := by
    rw [← total_keep]
    apply total_le
    intro y
    by_cases cy : C y
    · simpa only [keep,if_pos cy] using (root y cy).2
    simp [keep,cy]
  have rest := part_count sub
  have sz := residual_size (show support Q x from ⟨i,cs i hi⟩)
  have lost := part_cost Q sub
  have price := contacts k m d cs (S := diff R S) (fun _ t => t.1)
  have balance := part_mass Q sub C
  rw [mass_symm Q R C, mass_symm Q S C, mass_symm Q (diff R S) C] at balance
  apply deficit (p := count C) (M := edges (cut Q R)) (E := E)
    (H := mass Q C R) (w := w) (q := count (diff R S)) (n := order Q)
    (by unfold R; omega) (by omega) lo es (le_max_left ..)
  · have h : (4*(count S : Int)-E+1)/2 ≤ w := le_max_right ..
    unfold R at *
    omega
  · have z := lost.1
    unfold R E at *
    omega
  · intro t
    have z := lost.2 (by omega)
    unfold R E at *
    omega

end Erdos151.Order67.Master.SmallStar
