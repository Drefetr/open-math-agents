import Order67G11TriangleSevenBase
import Order67G11MixedTests

/-! Small neighbour-sum tests and lower bounds on minimum degrees. -/
namespace Erdos151.Order67.G11.TriangleSeven
open Finset SimpleGraph
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}

variable {q E : Nat}

def test (s q E d S : Nat) : Bool :=
  ((liftedTriangleRow s)[q-1-d]?).any fun t => decide (S+t ≤ E)

theorem local_test (R : Row G W (s+1) q E) (hs : s ≤ 13) (hx : x ∈ W) :
    test s q E (dg G W x) (arcs G (nb G W x) W) = true := by
  obtain ⟨f,hf,eq⟩ := row_delete R hx
  obtain ⟨t,ht,hl⟩ := floor R.tri hs hf.cap
  rw [hf.size] at ht
  rw [hf.sum] at hl
  unfold test
  rw [ht]
  exact decide_eq_true (by omega : arcs G (nb G W x) W + t ≤ E)

theorem row_degree (R : Row G W s q E) (_hx : x ∈ W) : dg G W x ≤ s := by
  refine R.cap _ sub_nb ?_
  intro i hi j hj ne ij
  exact R.tri _ (is3Clique_triple_iff.mpr ⟨(mem_nb.mp hi).2,(mem_nb.mp hj).2,ij⟩)

theorem nb_arcs_pos (hx : x ∈ W) : dg G W x ≤ arcs G (nb G W x) W := by
  have h := sum_le_sum (s := nb G W x) (f := fun _ => 1) (g := dg G W) (fun y hy =>
    dg_pos.mpr ⟨x,hx,(mem_nb.mp hy).2.symm⟩)
  rw [sum_const,smul_eq_mul,mul_one] at h
  exact h

theorem loses (_hx : x ∈ W) (hy : y ∈ A) (xy : G.Adj x y)
    (sub : A ⊆ W) : dg G (W \ A) x + 1 ≤ dg G W x := by
  conv_rhs => rw [dg_decompose sub]
  have h : 0 < dg G A x := dg_pos.mpr ⟨y,hy,xy⟩
  omega

theorem checked_test (R : Row G W (s+1) q E) (hs : s ≤ 13) (hx : x ∈ W)
    {p : Nat → Nat → Prop} [∀ d z, Decidable (p d z)]
    (ok : ((List.range (s+2)).all fun d => (List.range (E+1)).all fun z =>
      decide (d ≤ z → test s q E d z = true → p d z)) = true) :
    p (dg G W x) (arcs G (nb G W x) W) := by
  have bd : arcs G (nb G W x) W ≤ E := by
    obtain ⟨_,_,eq⟩ := row_delete R hx; omega
  exact of_decide_eq_true (checked_entry (checked_entry ok (row_degree R hx)) bd)
    (nb_arcs_pos hx) (local_test R hs hx)

theorem third {u : Fin n} (h : dg G W u = 2) (hx : x ∈ W) (hu : G.Adj u x) :
    ∃ y ∈ W, G.Adj u y ∧ y ≠ x ∧ arcs G (nb G W u) W = dg G W x + dg G W y := by
  have mem : x ∈ nb G W u := mem_nb.mpr ⟨hx,hu⟩
  have one : ((nb G W u).erase x).card = 1 := by rw [card_erase_of_mem mem,show (nb G W u).card = 2 from h]
  obtain ⟨y,hy⟩ := card_eq_one.mp one
  have ⟨ne,hb⟩ := mem_erase.mp (show y ∈ (nb G W u).erase x by rw [hy]; simp)
  refine ⟨y,(mem_nb.mp hb).1,(mem_nb.mp hb).2,ne,?_⟩
  unfold arcs
  rw [← add_sum_erase _ _ mem,hy,sum_singleton]

theorem adjacent_twos (R : Row G W (s+1) q E)
    (hx : x ∈ W) (hy : y ∈ W) (xy : G.Adj x y) (dx : dg G W x = 2) (dy : dg G W y = 2)
    (bounds : ∀ z ∈ W, 2 ≤ dg G W z ∧
      (dg G W z = 2 → arcs G (nb G W z) W ≤ 5))
    (prior : ∀ V, Row G V s (q-3) (E-5) → ∀ z ∈ V, 3 ≤ dg G V z) :
    arcs G (nb G W x) W = 4 := by
  obtain ⟨a,ha,_,_,ea⟩ := third dx hy xy
  have ax := (bounds a ha).1
  have ux := (bounds x hx).2 dx
  by_contra bad
  obtain ⟨z,hz,yz,ne,eq⟩ := third dy hx xy.symm
  have uy := (bounds y hy).2 dy
  obtain ⟨f,hf,e⟩ := row_delete R hx
  rw [dx, show q-1-2 = q-3 by omega,show f = E-5 by omega] at hf
  have restz : z ∈ rest G W x :=
    mem_rest.mpr ⟨hz,ne,fun xz => R.tri _ (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)⟩
  have hm := prior _ hf z restz
  have h : dg G (rest G W x) z + 1 ≤ dg G W z :=
    loses hz (mem_insert_of_mem (mem_nb.mpr ⟨hy,xy⟩)) yz.symm (insert_subset hx sub_nb)
  omega

theorem propagate (R : Row G W (s+1) q E)
    (bounds : ∀ z ∈ W, 2 ≤ dg G W z ∧
      (dg G W z = 2 → arcs G (nb G W z) W ≤ 5))
    (prior : ∀ V, Row G V s (q-3) (E-5) → ∀ z ∈ V, 3 ≤ dg G V z)
    (prior' : ∀ V, Row G V s (q-3) (E-4) → ∀ z ∈ V, 2 ≤ dg G V z)
    (hx : x ∈ W) : 3 ≤ dg G W x := by
  have h := bounds x hx
  by_contra! bad
  have dx : dg G W x = 2 := by omega
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (show (nb G W x).card = 2 from dx)
  have ⟨ha,xa⟩ := mem_nb.mp (show a ∈ nb G W x by rw [eq]; simp)
  have ⟨hb,xb⟩ := mem_nb.mp (show b ∈ nb G W x by rw [eq]; simp)
  have u := h.2 dx
  unfold arcs at u
  rw [eq,sum_pair ne] at u
  have ax := (bounds a ha).1
  have bx := (bounds b hb).1
  obtain ⟨y,hy,xy,dy⟩ : ∃ y ∈ W, G.Adj x y ∧ dg G W y = 2 := by
    by_cases ha2 : dg G W a = 2
    · exact ⟨a,ha,xa,ha2⟩
    · exact ⟨b,hb,xb,by omega⟩
  have sx := adjacent_twos R hx hy xy dx dy bounds prior
  have sy := adjacent_twos R hy hx xy.symm dy dx bounds prior
  obtain ⟨z,hz,yz,ne',e'⟩ := third dy hx xy.symm
  obtain ⟨f,hf,e⟩ := row_delete R hx
  rw [dx, show q-1-2 = q-3 by omega,show f = E-4 by omega] at hf
  have restz : z ∈ rest G W x :=
    mem_rest.mpr ⟨hz,ne',fun xz => R.tri _ (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)⟩
  have hm := prior' _ hf z restz
  have hl : dg G (rest G W x) z + 1 ≤ dg G W z :=
    loses hz (mem_insert_of_mem (mem_nb.mpr ⟨hy,xy⟩)) yz.symm (insert_subset hx sub_nb)
  omega

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem min15 (R : Row G W 5 15 25) (x) (hx : x ∈ W) : 3 ≤ dg G W x := by
  refine propagate R ?_ ?_ ?_ hx
  · intro z hz
    exact checked_test (p := fun d S => 2 ≤ d ∧ (d = 2 → S ≤ 5)) R (by decide) hz (by decide +kernel)
  · intro V h z hz
    exact checked_test (p := fun d _ => 3 ≤ d) h (by decide) hz (by decide +kernel)
  · intro V h z hz
    exact checked_test (p := fun d _ => 2 ≤ d) h (by decide) hz (by decide +kernel)

theorem min16 (R : Row G W 5 16 31) (x) (hx : x ∈ W) : 3 ≤ dg G W x := by
  refine propagate R ?_ ?_ ?_ hx
  · intro z hz
    exact checked_test (p := fun d S => 2 ≤ d ∧ (d = 2 → S ≤ 5)) R (by decide) hz (by decide +kernel)
  · intro V h z hz
    exact checked_test (p := fun d _ => 3 ≤ d) h (by decide) hz (by decide +kernel)
  · intro V h z hz
    exact checked_test (p := fun d _ => 2 ≤ d) h (by decide) hz (by decide +kernel)

theorem min18 (R : Row G W 6 18 30) (x) (hx : x ∈ W) : 3 ≤ dg G W x := by
  refine propagate R ?_ ?_ ?_ hx
  · intro z hz
    exact checked_test (p := fun d S => 2 ≤ d ∧ (d = 2 → S ≤ 5)) R (by decide) hz (by decide +kernel)
  · intro V h z hz
    exact min15 h z hz
  · intro V h z hz
    exact checked_test (p := fun d _ => 2 ≤ d) h (by decide) hz (by decide +kernel)

theorem min19 (R : Row G W 6 19 36) (x) (hx : x ∈ W) : 3 ≤ dg G W x := by
  refine propagate R ?_ ?_ ?_ hx
  · intro z hz
    exact checked_test (p := fun d S => 2 ≤ d ∧ (d = 2 → S ≤ 5)) R (by decide) hz (by decide +kernel)
  · intro V h z hz
    exact min16 h z hz
  · intro V h z hz
    exact checked_test (p := fun d _ => 2 ≤ d) h (by decide) hz (by decide +kernel)

theorem min22 (R : Row G W 7 22 41) (x) (hx : x ∈ W) : 3 ≤ dg G W x := by
  refine propagate R ?_ ?_ ?_ hx
  · intro z hz
    exact checked_test (p := fun d S => 2 ≤ d ∧ (d = 2 → S ≤ 5)) R (by decide) hz (by decide +kernel)
  · intro V h z hz
    exact min19 h z hz
  · intro V h z hz
    exact checked_test (p := fun d _ => 2 ≤ d) h (by decide) hz (by decide +kernel)

#print axioms min18
#print axioms min22
end Erdos151.Order67.G11.TriangleSeven
