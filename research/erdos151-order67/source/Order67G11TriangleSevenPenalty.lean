import Order67G11TriangleSevenDegrees

/-! Degree deficits in the neighbouring order-23 and order-27 rows. -/
namespace Erdos151.Order67.G11.TriangleSeven
open Finset SimpleGraph
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}

variable {q E : Nat}

theorem arcs_lower {m : Nat} (lo : ∀ y ∈ A, m ≤ dg G W y) :
    A.card*m ≤ arcs G A W := by
  have h := sum_le_sum (s := A) (f := fun _ => m) (g := dg G W) lo
  rw [sum_const,smul_eq_mul] at h
  exact h

theorem arcs_upper {m : Nat} (hi : ∀ y ∈ A, dg G W y ≤ m) :
    arcs G A W ≤ A.card*m := by
  have h := sum_le_sum (s := A) (f := dg G W) (g := fun _ => m) hi
  rw [sum_const,smul_eq_mul] at h
  exact h

theorem nb_lower {m : Nat} (lo : ∀ y ∈ nb G W x, m ≤ dg G W y) :
    dg G W x*m ≤ arcs G (nb G W x) W := arcs_lower lo

theorem nb_lower_one {m : Nat} (hy : y ∈ W) (xy : G.Adj x y)
    (lo : ∀ z ∈ W, m ≤ dg G W z) :
    dg G W y + (dg G W x-1)*m ≤ arcs G (nb G W x) W := by
  have h : y ∈ nb G W x := mem_nb.mpr ⟨hy,xy⟩
  have a := arcs_lower (A := (nb G W x).erase y) (m := m) (W := W) (G := G)
    (fun z hz => lo z (sub_nb (mem_erase.mp hz).2))
  rw [card_erase_of_mem h] at a
  unfold arcs
  rw [← add_sum_erase _ _ h]
  exact Nat.add_le_add_left a _

theorem penalty_bound (R : Row G W s q E) {p : Nat → Nat} {a b : Nat}
    (bound : ∀ x ∈ W, arcs G (nb G W x) W + a*dg G W x + p (dg G W x) ≤
      dg G W x * dg G W x + b) :
    a*(2*E) + (∑ x ∈ W, p (dg G W x)) ≤ q*b := by
  have h := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,dd,sum_add_distrib,sum_const,smul_eq_mul,
    R.size,show (∑ x ∈ W, dg G W x) = 2*E from R.sum] at h
  omega

theorem max18 (R : Row G W 6 18 30) (x) (hx : x ∈ W) : dg G W x ≤ 4 := by
  by_contra! bad
  have lo := min18 R
  have h (y) (hy : y ∈ nb G W x) : 4 ≤ dg G W y := by
    obtain ⟨hw,xy⟩ := mem_nb.mp hy
    have h1 := nb_lower_one hx xy.symm lo
    have h2 := checked_test (p := fun d S => d = 3 → S ≤ 10) R (by decide) hw (by decide +kernel)
    have := lo y hw
    omega
  have miss : x ∉ nb G W x := fun h => (mem_nb.mp h).2.ne rfl
  have lhs := nb_lower h
  have sz := card_erase_of_mem (show x ∈ W \ nb G W x from mem_sdiff.mpr ⟨hx,miss⟩)
  rw [card_sdiff_of_subset sub_nb,R.size] at sz
  have sec := arcs_lower (G := G) (W := W) (A := (W \ nb G W x).erase x)
    (m := 3) (fun z hz => lo z (mem_sdiff.mp (mem_erase.mp hz).2).1)
  rw [sz,show (nb G W x).card = dg G W x from rfl] at sec
  have sum := R.sum
  unfold arcs at sum sec lhs
  rw [← sum_sdiff (show nb G W x ⊆ W from sub_nb),
    ← add_sum_erase _ _ (show x ∈ W \ nb G W x from mem_sdiff.mpr ⟨hx,miss⟩)] at sum
  omega

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem reg23 (R : Row G W 7 23 46) (x) (hx : x ∈ W) : dg G W x = 4 := by
  let p (d : Nat) := if d = 4 then 0 else 1
  have B := penalty_bound R (p := p) (a := 2) (b := 8) (fun y hy =>
    checked_test (p := fun d S => S + 2*d + p d ≤ d*d+8) R (by decide) hy (by
      unfold p; decide +kernel))
  have small := single_le_sum (f := fun y => p (dg G W y)) (fun _ _ => Nat.zero_le _) hx
  by_contra ne
  have h : p (dg G W x) = 1 := if_neg ne
  omega

theorem drops (hx : x ∈ W) (hy : y ∈ W) (xy : G.Adj x y)
    (z) (yz : G.Adj y z) (hz : z ∈ W) (ne : z ≠ x) (tri : G.CliqueFree 3) :
    z ∈ rest G W x ∧ dg G (rest G W x) z + 1 ≤ dg G W z :=
  ⟨mem_rest.mpr ⟨hz,ne,fun xz => tri _ (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)⟩,
    loses hz (mem_insert_of_mem (mem_nb.mpr ⟨hy,xy⟩)) yz.symm (insert_subset hx sub_nb)⟩

theorem strict_three (R : Row G W 8 27 58) (hx : x ∈ W) (dx : dg G W x = 3) :
    arcs G (nb G W x) W ≤ 11 := by
  have ub := checked_test (p := fun d S => d=3 → S≤12) R (by decide) hx (by decide +kernel)
  by_contra! bad
  obtain ⟨f,hf,e⟩ := row_delete R hx
  rw [dx,show f = 46 by omega] at hf
  have h (y) (hy : y ∈ nb G W x) : 5 ≤ dg G W y := by
    obtain ⟨hw,xy⟩ := mem_nb.mp hy
    have lo := arcs_lower (G := G) (W := W) (A := (nb G W y).erase x) (m := 5) (by
      intro z hz
      obtain ⟨ne,h⟩ := mem_erase.mp hz
      have ⟨r,l⟩ := drops hx hw xy z (mem_nb.mp h).2 (sub_nb h) ne R.tri
      have := reg23 hf z r
      omega)
    have hm : x ∈ nb G W y := mem_nb.mpr ⟨hx,xy.symm⟩
    rw [card_erase_of_mem hm,show (nb G W y).card = dg G W y from rfl] at lo
    have bd := checked_test (p := fun d S => d ≤ 4 → S < 3+(d-1)*5)
      R (by decide) hw (by decide +kernel)
    unfold arcs at lo bd
    rw [← add_sum_erase _ _ hm] at bd
    omega
  have := nb_lower h
  omega


def penalty27 (d : Nat) := if d = 4 ∨ d = 5 then 0 else if d = 3 ∨ d = 6 then 2 else 4

theorem degree27 (R : Row G W 8 27 58) (x) (hx : x ∈ W) : dg G W x = 4 ∨ dg G W x = 5 := by
  have B := penalty_bound R (p := penalty27) (a := 3) (b := 13) (fun y hy =>
    checked_test (p := fun d S => (d=3 → S≤11) → S + 3*d + penalty27 d ≤ d*d+13)
      R (by decide) hy (by unfold penalty27; decide +kernel) (strict_three R hy))
  have small (y) (hy : y ∈ W) : penalty27 (dg G W y) ≤ 3 := by
    have h := single_le_sum (f := fun z => penalty27 (dg G W z)) (fun _ _ => Nat.zero_le _) hy
    omega
  have lo (y) (hy : y ∈ W) : 4 ≤ dg G W y := by
    have h := small y hy
    unfold penalty27 at h
    split at h
    · omega
    split at h
    · by_contra! bad
      have dy : dg G W y = 3 := by omega
      have s : ∀ z ∈ nb G W y, 4 ≤ dg G W z := by
        intro z hz
        have ⟨hw,yz⟩ := mem_nb.mp hz
        have l := sum_le_sum_of_subset (f := fun v => penalty27 (dg G W v))
          (show ({y,z} : Finset (Fin n)) ⊆ W from insert_subset hy (singleton_subset_iff.mpr hw))
        rw [sum_pair yz.ne] at l
        have h' : penalty27 (dg G W y) = 2 := by rw [dy]; decide
        have p : penalty27 (dg G W z) ≤ 1 := by omega
        unfold penalty27 at p
        split_ifs at p <;> omega
      have := nb_lower s
      have := strict_three R hy dy
      omega
    · omega
  have h := small x hx
  unfold penalty27 at h
  by_contra bad
  rw [if_neg bad] at h
  have := lo x hx
  have dx : dg G W x = 6 := by split at h <;> omega
  have m (y) (hy : y ∈ nb G W x) : 5 ≤ dg G W y := by
    have ⟨hw,xy⟩ := mem_nb.mp hy
    have l := nb_lower_one hx xy.symm lo
    have p := checked_test (p := fun d S => d=4 → S≤17) R (by decide) hw (by decide +kernel)
    have := lo y hw
    omega
  have := nb_lower m
  have := checked_test (p := fun d S => d=6 → S≤29) R (by decide) hx (by decide +kernel)
  omega

#print axioms degree27
end Erdos151.Order67.G11.TriangleSeven
