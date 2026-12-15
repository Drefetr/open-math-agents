import Order67G11TriangleSevenRoot

/-! At the retained order-22 row, the degree-three vertices with only
one degree-three neighbour occur in isolated pairs. -/
namespace Erdos151.Order67.G11.TriangleSeven
open Finset SimpleGraph
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}

structure Child (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) extends Row G W 7 22 41 where
  upper : ∀ z ∈ W, dg G W z ≤ 5
  many : 2 ≤ (cls G W 5).card

noncomputable abbrev L (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) := cls G W 3
noncomputable def H (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) := W \ L G W
noncomputable def P (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :=
  (L G W).filter fun z => dg G (L G W) z = 1
noncomputable def C (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) := L G W \ P G W

theorem h_sub : H G W ⊆ W := sdiff_subset
theorem p_sub : P G W ⊆ L G W := filter_subset _ _
theorem c_sub : C G W ⊆ L G W := sdiff_subset
theorem lh : (L G W).card + (H G W).card = W.card := by
  have h := card_le_card (cls_sub (G := G) (W := W) (d := 3))
  unfold H L
  rw [card_sdiff_of_subset cls_sub]; omega
theorem pc : (P G W).card + (C G W).card = (L G W).card := by
  have h := card_le_card (p_sub (G := G) (W := W))
  unfold C
  rw [card_sdiff_of_subset p_sub]; omega

variable (R : Child G W)
include R

theorem child_degree (hx : x ∈ W) : 3 ≤ dg G W x ∧ dg G W x ≤ 5 :=
  ⟨min22 R.toRow _ hx,R.upper _ hx⟩

theorem low_count : (L G W).card = 6 + (cls G W 5).card := by
  have bound (x) (hx : x ∈ W) :
      dg G W x + (if dg G W x = 3 then 1 else 0) = 4 + (if dg G W x = 5 then 1 else 0) := by
    have := child_degree R hx
    split_ifs <;> omega
  have h := sum_congr (rfl : W=W) bound
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,sum_const,smul_eq_mul,
    R.size,show (∑ x ∈ W, dg G W x) = 82 from R.sum] at h
  unfold L cls
  omega

theorem neighbors_eq (x : Fin n) :
    arcs G (nb G W x) W + dg G (L G W) x = 4*dg G W x + dg G (cls G W 5) x := by
  have bound (y) (hy : y ∈ nb G W x) :
      dg G W y + (if dg G W y = 3 then 1 else 0) = 4 + (if dg G W y = 5 then 1 else 0) := by
    have := child_degree R (sub_nb hy)
    split_ifs <;> omega
  have h := sum_congr (rfl : nb G W x=nb G W x) bound
  rw [sum_add_distrib,sum_add_distrib,← dg_filter,← dg_filter,sum_const,smul_eq_mul,Nat.mul_comm _ 4] at h
  exact h

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem local_caps (hx : x ∈ W) :
    (dg G W x = 3 → arcs G (nb G W x) W ≤ 11) ∧
    (dg G W x = 4 → arcs G (nb G W x) W ≤ 16) ∧
    (dg G W x = 5 → arcs G (nb G W x) W ≤ 21) :=
  checked_test (p := fun d z => (d=3 → z≤11) ∧ (d=4 → z≤16) ∧ (d=5 → z≤21))
    R.toRow (by decide) hx (by decide +kernel)

theorem tight18 (hx : x ∈ L G W) (eq : arcs G (nb G W x) W = 11) :
    Row G (rest G W x) 6 18 30 := by
  obtain ⟨hw,dx⟩ := mem_cls.mp hx
  obtain ⟨f,hf,e⟩ := row_delete R.toRow hw
  rw [dx,show f=30 by omega] at hf
  exact hf

theorem unique_low (hx : x ∈ L G W) (eq : arcs G (nb G W x) W = 11)
    (hy : y ∈ W) (xy : G.Adj x y) : dg G (L G W) y = 1 := by
  have mem : x ∈ nb G (L G W) y := mem_nb.mpr ⟨hx,xy.symm⟩
  have e : nb G (L G W) y = {x} := by
    ext z
    rw [mem_singleton]
    refine ⟨fun h => ?_,fun h => h.symm ▸ mem⟩
    by_contra ne
    obtain ⟨hz,yz⟩ := mem_nb.mp h
    have ⟨w,d⟩ := mem_cls.mp hz
    have ⟨a,b⟩ := drops (cls_sub hx) hy xy z yz w ne R.tri
    have := min18 (tight18 R hx eq) z a
    omega
  rw [dg,e,card_singleton]

theorem low_local (hx : x ∈ L G W) :
    1 ≤ dg G (L G W) x ∧ dg G (cls G W 5) x = 0 := by
  have ⟨w,d⟩ := mem_cls.mp hx
  have u := (local_caps R w).1 d
  have e := neighbors_eq R x
  have l : 1 ≤ dg G (L G W) x := by omega
  refine ⟨l,?_⟩
  by_contra bad
  have y := dg_pos.mp (show 0 < dg G (L G W) x by omega)
  obtain ⟨y,hy,xy⟩ := y
  have z := dg_pos.mp (show 0 < dg G (cls G W 5) x by omega)
  obtain ⟨z,hz,xz⟩ := z
  have zy := nb_lower_one (mem_cls.mp hz).1 xz (min22 R.toRow)
  have dz := (mem_cls.mp hz).2
  have b := unique_low R hx (by omega) (cls_sub hy) xy
  have eqy := neighbors_eq R y
  have dy := (mem_cls.mp hy).2
  have uy := (local_caps R (cls_sub hy)).1 dy
  have := unique_low R hy (by omega) w xy.symm
  omega

theorem pair_tight (hx : x ∈ P G W) : arcs G (nb G W x) W = 11 := by
  have ⟨a,b⟩ := mem_filter.mp hx
  have d := (mem_cls.mp a).2
  have l := (low_local R a).2
  have h := neighbors_eq R x
  omega

theorem mates (hx : x ∈ P G W) (hy : y ∈ L G W) (xy : G.Adj x y) :
    y ∈ P G W :=
  mem_filter.mpr ⟨hy,unique_low R (p_sub hx) (pair_tight R hx) (cls_sub hy) xy⟩

theorem five_lo (hx : x ∈ cls G W 5) :
    4 ≤ dg G (cls G W 4) x := by
  have ⟨w,d⟩ := mem_cls.mp hx
  have h3 : dg G (L G W) x = 0 := by
    by_contra! bad
    obtain ⟨y,hy,xy⟩ := dg_pos.mp (Nat.pos_of_ne_zero bad)
    have h := (low_local R hy).2
    have := dg_pos.mpr ⟨x,hx,xy.symm⟩
    omega
  have u := (local_caps R w).2.2 d
  have e := neighbors_eq R x
  have de : dg G W x = dg G (cls G W 4) x + dg G (cls G W 5) x := by
    have h (z) (hz : z ∈ nb G W x) :
        1 = (if dg G W z = 4 then 1 else 0) + (if dg G W z = 5 then 1 else 0) := by
      have a := child_degree R (sub_nb hz)
      have no : dg G W z ≠ 3 := fun b =>
        (Nat.ne_of_gt (dg_pos.mpr ⟨z,mem_cls.mpr ⟨sub_nb hz,b⟩,(mem_nb.mp hz).2⟩)) h3
      split_ifs <;> omega
    have b := sum_congr (rfl : nb G W x = nb G W x) h
    rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← dg_filter,← dg_filter] at b
    exact b
  omega

theorem cross :
    (cls G W 5).card*4 ≤ arcs G (L G W) (H G W) := by
  have sub : cls G W 4 ⊆ H G W := fun y hy =>
    mem_sdiff.mpr ⟨cls_sub hy,fun a => by have := (mem_cls.mp hy).2; have := (mem_cls.mp a).2; omega⟩
  have b := arcs_lower (A := cls G W 5) (fun _ h => five_lo R h)
  rw [arcs_comm] at b
  rw [arcs_comm]
  refine b.trans ((sum_le_sum (g := dg G (L G W)) ?_).trans (sum_le_sum_of_subset sub))
  intro y hy
  have d := (mem_cls.mp hy).2
  have h := neighbors_eq R y
  have := (local_caps R (cls_sub hy)).2.1 d
  omega

theorem few_fives (hx : x ∈ P G W) : (cls G W 5).card ≤ 2 := by
  have d := (mem_cls.mp (p_sub hx)).2
  have a := (low_local R (p_sub hx)).2
  have r := tight18 R (p_sub hx) (pair_tight R hx)
  have empty : cls G (rest G W x) 5 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨h,e⟩ := mem_cls.mp hi
    have := max18 r i h
    omega
  have bound (y) (hy : y ∈ nb G W x) :
      dg G (cls G W 5) y + (if dg G W y = 3 then 1 else 0) ≤ 1 := by
    obtain ⟨hw,xy⟩ := mem_nb.mp hy
    have q := unique_low R (p_sub hx) (pair_tight R hx) hw xy
    have he := neighbors_eq R y
    have hz := child_degree R hw
    have cap := local_caps R hw
    split
    · next h => have := (low_local R (mem_cls.mpr ⟨hw,h⟩)).2; omega
    · have no : dg G W y ≠ 5 := fun h =>
        (Nat.ne_of_gt (dg_pos.mpr ⟨y,mem_cls.mpr ⟨hw,h⟩,xy⟩)) a
      omega
  have b := sum_le_sum bound
  rw [sum_add_distrib,← dg_filter,sum_const,smul_eq_mul,mul_one] at b
  change arcs G (nb G W x) (cls G W 5) + dg G (L G W) x ≤ dg G W x at b
  have t := survivors (cls_sub (p_sub hx)) (d := 5) (by omega : dg G W x ≠ 5)
  have one : dg G (L G W) x = 1 := (mem_filter.mp hx).2
  rw [empty,card_empty] at t
  omega

theorem counts22 : (cls G W 5).card = 2 ∧ (L G W).card = 8 ∧ (H G W).card = 14 := by
  have lo := R.many
  have e := low_count R
  have sz := lh (G := G) (W := W)
  rw [R.size] at sz
  by_cases h : (P G W).Nonempty
  · obtain ⟨x,hx⟩ := h; have := few_fives R hx; omega
  have b : arcs G (L G W) (H G W) ≤ (L G W).card*1 := by
    apply arcs_upper
    intro y hy
    have a := (low_local R hy).1
    have d := (mem_cls.mp hy).2
    have no : dg G (L G W) y ≠ 1 := fun q => h ⟨y,mem_filter.mpr ⟨hy,q⟩⟩
    have eq : dg G W y = dg G (L G W) y + dg G (H G W) y := dg_decompose cls_sub
    omega
  have c := cross R
  omega

#print axioms counts22
end Erdos151.Order67.G11.TriangleSeven
