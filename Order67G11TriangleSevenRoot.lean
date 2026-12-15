import Order67G11TriangleSevenPenalty

/-! A tight degree-four deletion retains at least two vertices of degree five. -/
namespace Erdos151.Order67.G11.TriangleSeven
open Finset SimpleGraph
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}

noncomputable def cls (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (d : Nat) :=
  W.filter fun y => dg G W y = d

@[simp] theorem mem_cls {d : Nat} : x ∈ cls G W d ↔ x ∈ W ∧ dg G W x = d := mem_filter
theorem cls_sub {d : Nat} : cls G W d ⊆ W := filter_subset _ _

theorem high_eq27 (R : Row G W 8 27 58) (x : Fin n) :
    arcs G (nb G W x) W = 4*dg G W x + dg G (cls G W 5) x := by
  unfold arcs cls
  rw [dg_filter]
  have h : 4*dg G W x = ∑ _y ∈ nb G W x, 4 := by simp [smul_eq_mul,dg,mul_comm]
  rw [h,← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  have := degree27 R y (sub_nb hy)
  split <;> omega

theorem five_count (R : Row G W 8 27 58) : (cls G W 5).card = 8 := by
  have h : arcs G W W = W.card*4 + (cls G W 5).card := by
    unfold arcs cls
    rw [card_filter,← smul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    have := degree27 R y hy
    split <;> omega
  rw [R.sum,R.size] at h
  omega

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem five_cap (R : Row G W 8 27 58) (hx : x ∈ W) :
    dg G (cls G W 5) x ≤ (if dg G W x = 5 then 3 else 1) := by
  have a := checked_test (p := fun d S => (d = 4 → S ≤ 17) ∧ (d = 5 → S ≤ 23))
    R (by decide) hx (by decide +kernel)
  have h := high_eq27 R x
  have := degree27 R x hx
  split <;> omega

theorem matched (R : Row G W 8 27 58) :
    ∃ x ∈ W, dg G W x = 4 ∧ dg G (cls G W 5) x = 1 ∧
      arcs G (nb G W x) (cls G W 5) ≤ 5 := by
  let H := cls G W 5
  let L := W \ H
  let Z := L.filter fun x => dg G H x = 0
  have hc : H.card = 8 := five_count R
  have sub : H ⊆ W := cls_sub
  have lc : L.card = 19 := by unfold L; rw [card_sdiff_of_subset sub,R.size,hc]
  have ll (x) (hx : x ∈ L) : x ∈ W ∧ dg G W x = 4 ∧ dg G H x ≤ 1 := by
    have ⟨w,h⟩ := mem_sdiff.mp hx
    have a : dg G W x ≠ 5 := fun e => h (mem_cls.mpr ⟨w,e⟩)
    exact ⟨w,(degree27 R x w).resolve_right a,by simpa [a] using five_cap R w⟩
  have low : arcs G L H + Z.card = 19 := by
    unfold arcs Z
    rw [card_filter,← sum_add_distrib]
    calc
      _ = ∑ _i ∈ L, 1 := sum_congr rfl fun i hi => by have := (ll i hi).2.2; split <;> omega
      _ = _ := by simp [lc]
  have hh : arcs G H H ≤ H.card*3 := arcs_upper fun i hi =>
    (five_cap R (sub hi)).trans (by split <;> omega)
  have mass : arcs G H W = H.card*5 := by
    have same := sum_congr (rfl : H=H) (f := dg G W) (g := fun _ => 5)
      (fun i hi => (mem_cls.mp hi).2)
    rw [sum_const,smul_eq_mul] at same
    exact same
  rw [arcs_comm G H W] at mass
  have eq : arcs G W H = arcs G H H + arcs G L H := by
    conv_lhs => lhs; rw [← union_sdiff_of_subset sub]
    exact arcs_union (disjoint_left.mpr fun _ hi h => (mem_sdiff.mp h).2 hi)
  obtain ⟨e,ee⟩ := arcs_even G H
  have pos : 0 < Z.card := by omega
  have few : Z.card ≤ 3 := by omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  have ⟨wz,dz,_⟩ := ll z (mem_filter.mp hz).1
  have zero : dg G H z = 0 := (mem_filter.mp hz).2
  obtain ⟨x,hx,ne⟩ : ∃ x ∈ nb G W z, x ∉ Z := by
    by_contra! bad
    have h := card_le_card (show nb G W z ⊆ Z from bad)
    change dg G W z ≤ _ at h
    omega
  have ⟨wx,zx⟩ := mem_nb.mp hx
  have lx : x ∈ L := mem_sdiff.mpr ⟨wx,fun h => (Nat.ne_of_gt (dg_pos.mpr ⟨x,h,zx⟩)) zero⟩
  have ⟨_,dx,l⟩ := ll x lx
  have one : dg G H x = 1 := by
    have bad : dg G H x ≠ 0 := fun h => ne (mem_filter.mpr ⟨lx,h⟩)
    omega
  refine ⟨x,wx,dx,one,?_⟩
  have bound (i) (hi : i ∈ nb G W x) : dg G H i + (if z=i then 1 else 0) ≤
      1 + 2*(if dg G W i = 5 then 1 else 0) := by
    by_cases h : z=i
    · subst i; rw [zero]; split_ifs <;> omega
    · have b : dg G H i ≤ _ := five_cap R (sub_nb hi)
      rw [if_neg h]; split_ifs at * <;> omega
  have h := sum_le_sum bound
  have marker : (∑ i ∈ nb G W x, if z=i then 1 else 0) = 1 := by
    simp [wz,zx.symm]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,marker,← dg_filter,sum_const,smul_eq_mul,
    mul_one] at h
  change arcs G (nb G W x) H + 1 ≤ dg G W x + 2*dg G H x at h
  change arcs G (nb G W x) H ≤ 5
  omega

theorem survivors (hx : x ∈ W) {d : Nat} (dx : dg G W x ≠ d) :
    (cls G W d).card ≤ (cls G (rest G W x) d).card + dg G (cls G W d) x +
        arcs G (nb G W x) (cls G W d) := by
  let H := cls G W d
  let N := nb G W x
  have part (y) (hy : y ∈ H) :
      1 ≤ (if y ∈ cls G (rest G W x) d then 1 else 0) +
        (if G.Adj x y then 1 else 0) + dg G N y := by
    obtain ⟨w,dy⟩ := mem_cls.mp hy
    by_cases a : G.Adj x y
    · rw [if_pos a]; omega
    by_cases h : dg G N y = 0
    · have e := dg_decompose (G := G) (x := y) (W := W)
        (insert_subset hx (show N ⊆ W from sub_nb))
      have no : x ∉ N := fun b => (mem_nb.mp b).2.ne rfl
      have t : dg G (insert x N) y = 0 := by
        rw [dg_eq,sum_insert no,← dg_eq,h,if_neg (fun h => a h.symm)]
      have yr : y ∈ rest G W x := mem_rest.mpr ⟨w,fun e => dx (e ▸ dy),a⟩
      have ye : dg G (rest G W x) y = d := by
        change dg G (W \ insert x N) y = d
        omega
      rw [if_pos (mem_cls.mpr ⟨yr,ye⟩)]; omega
    · omega
  have b := sum_le_sum part
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← dg_eq,sum_const,smul_eq_mul,mul_one] at b
  have c : (H.filter fun y => y ∈ cls G (rest G W x) d).card ≤ (cls G (rest G W x) d).card :=
    card_le_card fun _ ha => (mem_filter.mp ha).2
  rw [arcs_comm]
  exact b.trans (Nat.add_le_add_right (Nat.add_le_add_right c _) _)

theorem triangle_child (R : Row G W 8 27 58) :
    ∃ V, Row G V 7 22 41 ∧ (∀ z ∈ V, dg G V z ≤ 5) ∧ 2 ≤ (cls G V 5).card := by
  obtain ⟨x,hx,dx,one,sm⟩ := matched R
  obtain ⟨f,hf,eq⟩ := row_delete R hx
  rw [high_eq27 R,dx,one] at eq
  rw [dx,show f = 41 by omega] at hf
  refine ⟨_,hf,?_,?_⟩
  · intro z hz
    have a := degree27 R z (mem_rest.mp hz).1
    exact (dg_mono sdiff_subset).trans (by omega)
  · have a := survivors hx (d := 5) (by omega : dg G W x ≠ 5)
    rw [five_count R] at a
    omega

#print axioms triangle_child
end Erdos151.Order67.G11.TriangleSeven
