import Order67G11TriangleSevenPairs

/-! At order 26 the total degree deficit allows at most three
degree-three vertices. Each must have two neighbours among them. -/
namespace Erdos151.Order67.G11.TriangleSeven
open Finset SimpleGraph
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}


def penalty26 (d : Nat) := if d ≤ 2 then 5 else if d = 3 then 2 else 0

set_option maxHeartbeats 0 in
theorem impossible26 (R : Row G W 8 26 51) : False := by
  have B := penalty_bound R (p := penalty26) (a := 3) (b := 12) (fun y hy =>
    checked_test (p := fun d S => S + 3*d + penalty26 d ≤ d*d+12) R (by decide) hy
      (by unfold penalty26; decide +kernel))
  have lo (x) (hx : x ∈ W) : 3 ≤ dg G W x := by
    by_contra! bad
    have s : ∀ y ∈ nb G W x, 3 ≤ dg G W y := by
      intro y hy
      obtain ⟨hw,xy⟩ := mem_nb.mp hy
      have l := sum_le_sum_of_subset (f := fun v => penalty26 (dg G W v))
        (show ({x,y} : Finset (Fin n)) ⊆ W from insert_subset hx (singleton_subset_iff.mpr hw))
      rw [sum_pair xy.ne] at l
      have pa : penalty26 (dg G W x) + penalty26 (dg G W y) ≤ 6 := by omega
      unfold penalty26 at pa
      split_ifs at pa <;> omega
    have h := nb_lower s
    have c := checked_test (p := fun d S => d ≤ 2 → S < d*3) R (by decide) hx (by decide +kernel)
    omega
  have sz : (L G W).card ≤ 3 := by
    have lim := sum_le_sum_of_subset (f := fun v => penalty26 (dg G W v))
      (show L G W ⊆ W from cls_sub)
    have eq (v) (hv : v ∈ L G W) : penalty26 (dg G W v) = 2 := by
      rw [(mem_cls.mp hv).2]; decide
    rw [sum_congr rfl eq,sum_const,smul_eq_mul] at lim
    omega
  have low (x) (hx : x ∈ L G W) : 2 ≤ dg G (L G W) x := by
    have e := (mem_cls.mp hx).2
    have h := checked_test (p := fun d S => d = 3 → S ≤ 10)
      R (by decide) (cls_sub hx) (by decide +kernel) e
    have b (y) (hy : y ∈ nb G W x) :
        4 ≤ dg G W y + (if dg G W y = 3 then 1 else 0) := by
      have := lo y (sub_nb hy)
      split <;> omega
    have r := sum_le_sum b
    rw [sum_const,smul_eq_mul,sum_add_distrib,← dg_filter] at r
    change dg G W x*4 ≤ arcs G (nb G W x) W + dg G (L G W) x at r
    omega
  have pos : 0 < (L G W).card := by
    by_contra! no
    have l := arcs_lower (A := W) (W := W) (G := G) (m := 4) (by
      intro x hx
      have := lo x hx
      have ne : dg G W x ≠ 3 := fun h =>
        (Nat.not_lt.mpr no) (card_pos.mpr ⟨x,mem_cls.mpr ⟨hx,h⟩⟩)
      omega)
    rw [R.size,R.sum] at l
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have dx := low x hx
  obtain ⟨y,hy,xy⟩ := dg_pos.mp (show 0 < dg G (L G W) x by omega)
  have dy := low y hy
  have dis := adj_bound (W := L G W) R.tri xy
  omega

theorem lift826 {E : Nat} (hf : TriangleFloor.Feasible 8 26 E) : 52 ≤ E := by
  obtain ⟨t,ht,he⟩ := lifted_triangle_covered (by decide : 8 ≤ 13) hf
  change some 51 = some t at ht
  have := Option.some.inj ht
  by_contra! bad
  have ee : E = 51 := by omega
  obtain ⟨G,tri,cap,edge⟩ := hf
  apply impossible26 (G := G) (W := univ)
  refine ⟨tri,fun T _ h => cap T h,by simp,?_⟩
  rw [← ee,← edge,← G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  have eq : nb G univ i = G.neighborFinset i := by
    ext j; simp
  rw [dg,eq,card_neighborFinset_eq_degree]

#print axioms lift826
end Erdos151.Order67.G11.TriangleSeven
