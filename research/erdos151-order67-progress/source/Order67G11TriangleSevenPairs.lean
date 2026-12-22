import Order67G11TriangleSevenChild

/-! A low independent four must meet at least six of the fourteen high
vertices. This forces four isolated-pair endpoints and a square. -/
namespace Erdos151.Order67.G11.TriangleSeven
open Finset SimpleGraph
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}

noncomputable def touch (G : SimpleGraph (Fin n)) (W A : Finset (Fin n)) :=
  W.filter fun y => 0 < dg G A y

theorem touch_sub : touch G W A ⊆ W := filter_subset _ _

@[simp] theorem mem_touch : x ∈ touch G W A ↔ x ∈ W ∧ ∃ y ∈ A, G.Adj x y := by
  rw [touch,mem_filter,dg_pos]

theorem touch_union (G : SimpleGraph (Fin n)) (W A B : Finset (Fin n)) :
    touch G W (A ∪ B) = touch G W A ∪ touch G W B := by
  ext v
  simp only [mem_touch,mem_union]
  grind

theorem touch_le : (touch G W A).card ≤ arcs G A W := by
  rw [arcs_comm]
  unfold touch arcs
  rw [card_filter]
  apply sum_le_sum
  intro i _
  split <;> omega

theorem cap_size {q : Nat} (tri : G.CliqueFree 3) (hs : s ≤ 13)
    (limit : (liftedTriangleRow s).length ≤ q+1) (cap : Cap G W s) :
    W.card ≤ q := by
  obtain ⟨t,ht,_⟩ := floor tri hs cap
  by_contra! bad
  rw [List.getElem?_eq_none (by omega)] at ht
  contradiction

theorem pick_indep {r : Nat} (h : ¬ Cap G W r) :
    ∃ A ⊆ W, A.card = r+1 ∧ G.IsIndepSet A := by
  unfold Cap at h
  push Not at h
  obtain ⟨T,sub,hi,big⟩ := h
  obtain ⟨U,hU,sz⟩ := exists_subset_card_eq (show r+1 ≤ T.card from big)
  exact ⟨U,Subset.trans hU sub,sz,fun _ a _ b => hi (hU a) (hU b)⟩

theorem adj_disj (tri : G.CliqueFree 3) (xy : G.Adj x y) :
    Disjoint (nb G W x) (nb G W y) :=
  disjoint_left.mpr fun _ a b =>
    tri _ (is3Clique_triple_iff.mpr ⟨xy,(mem_nb.mp a).2,(mem_nb.mp b).2⟩)

theorem adj_bound (tri : G.CliqueFree 3) (xy : G.Adj x y) :
    dg G W x + dg G W y ≤ W.card := by
  rw [dg,dg,← card_union_of_disjoint (adj_disj tri xy)]
  exact card_le_card (union_subset sub_nb sub_nb)

variable (R : Child G W)
include R

theorem residual_cap (sub : A ⊆ L G W) (size : A.card = 4) (hi : G.IsIndepSet A) :
    Cap G (H G W \ touch G (H G W) A) 3 := by
  refine cap_residual R.cap hi (Subset.trans sub cls_sub) (by omega)
    (Subset.trans sdiff_subset h_sub) (disjoint_left.mpr ?_) ?_
  · intro y hy h
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 (sub hy)
  · intro y hy z hz yz
    have ⟨w,e⟩ := mem_sdiff.mp hz
    exact e (mem_touch.mpr ⟨w,y,hy,yz.symm⟩)

theorem touch_six (sub : A ⊆ L G W) (size : A.card = 4) (hi : G.IsIndepSet A) :
    6 ≤ (touch G (H G W) A).card := by
  have h := cap_size (q := 8) R.tri (by decide) (by decide) (residual_cap R sub size hi)
  rw [card_sdiff_of_subset touch_sub,(counts22 R).2.2] at h
  omega

theorem paired (hx : x ∈ P G W) :
    dg G (P G W) x = 1 ∧ dg G (H G W) x = 2 := by
  have h := (mem_filter.mp hx).2
  have eq : nb G (P G W) x = nb G (L G W) x := by
    ext y
    rw [mem_nb,mem_nb]
    exact ⟨fun a => ⟨p_sub a.1,a.2⟩,fun b => ⟨mates R hx b.1 b.2,b.2⟩⟩
  have d := (mem_cls.mp (p_sub hx)).2
  have e : dg G W x = dg G (L G W) x + dg G (H G W) x := dg_decompose cls_sub
  exact ⟨by rw [dg,eq]; exact h, by omega⟩

theorem other (hx : x ∈ C G W) :
    2 ≤ dg G (C G W) x ∧ dg G (H G W) x ≤ 1 := by
  obtain ⟨l,p⟩ := mem_sdiff.mp hx
  have d := (mem_cls.mp l).2
  have e : dg G W x = dg G (L G W) x + dg G (H G W) x := dg_decompose cls_sub
  have f : dg G (L G W) x = dg G (P G W) x + dg G (C G W) x := dg_decompose p_sub
  have b : dg G (P G W) x = 0 := by
    by_contra h
    obtain ⟨y,hy,xy⟩ := dg_pos.mp (Nat.pos_of_ne_zero h)
    exact p (mates R hy l xy.symm)
  have a := (low_local R l).1
  have ne : dg G (L G W) x ≠ 1 := fun h => p (mem_filter.mpr ⟨l,h⟩)
  omega

theorem count_pairs : (P G W).card = 4 ∧ (C G W).card = 4 := by
  have c := counts22 R
  have size := pc (G := G) (W := W)
  have arc : arcs G (P G W) (P G W) = (P G W).card := by
    have h := sum_congr (rfl : P G W = P G W) (f := dg G (P G W))
      (g := fun _ => 1) (fun x hx => (paired R hx).1)
    rw [sum_const,smul_eq_mul,mul_one] at h
    exact h
  obtain ⟨e,ee⟩ := arcs_even G (P G W)
  have cap : arcs G (H G W) (P G W) ≤ (H G W).card*1 := by
    apply arcs_upper
    intro y hy
    by_cases h : dg G (P G W) y = 0
    · omega
    obtain ⟨x,hx,yx⟩ := dg_pos.mp (Nat.pos_of_ne_zero h)
    have u := unique_low R (p_sub hx) (pair_tight R hx) (h_sub hy) yx.symm
    exact (dg_mono p_sub).trans_eq u
  rw [arcs_comm] at cap
  have lo := arcs_lower (G := G) (W := H G W) (A := P G W)
    (m := 2) (fun x hx => (paired R hx).2.ge)
  have pos : 0 < (C G W).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have dx := (other R hx).1
  obtain ⟨y,hy,xy⟩ := dg_pos.mp (show 0 < dg G (C G W) x by omega)
  have dy := (other R hy).1
  have add := adj_bound (W := C G W) R.tri xy
  by_contra bad
  by_cases nu : (P G W).card = 0
  · have sub : L G W ⊆ C G W := by
      simp only [C,card_eq_zero.mp nu,sdiff_empty,Subset.refl]
    have cr := cross R
    have a : arcs G (L G W) (L G W) + arcs G (L G W) (H G W) = (L G W).card*3 := by
      unfold arcs
      rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun z hz => (dg_decompose cls_sub).symm.trans (mem_cls.mp hz).2
    obtain ⟨A,subA,sz,hi⟩ := pick_indep (r := 3) (G := G) (W := L G W) (by
      intro h
      obtain ⟨t,ht,he⟩ := floor R.tri (by decide) h
      rw [c.2.1] at ht
      change some 10 = some t at ht
      have := Option.some.inj ht
      omega)
    have h := (touch_six R subA sz hi).trans touch_le
    have lim := arcs_upper (G := G) (A := A) (W := H G W)
      (m := 1) (fun z hz => (other R (sub (subA hz))).2)
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero nu)
  obtain ⟨A,subA,sz,hi⟩ := pick_indep (r := 2) (G := G) (W := C G W) (by
    intro h
    have := cap_size (q := 5) R.tri (by decide) (by decide) h
    omega)
  have nz : z ∉ A := fun h => (mem_sdiff.mp (subA h)).2 hz
  have mix : G.IsIndepSet (↑(insert z A) : Set (Fin n)) := by
    have miss (a) (ha : a ∈ A) (za : G.Adj z a) :=
      (mem_sdiff.mp (subA ha)).2 (mates R hz (c_sub (subA ha)) za)
    intro a ha b hb ne ab
    rcases mem_insert.mp ha with rfl|a' <;> rcases mem_insert.mp hb with rfl|b'
    · exact ne rfl
    · exact miss b b' ab
    · exact miss a a' ab.symm
    · exact hi a' b' ne ab
  have h := (touch_six R (insert_subset (p_sub hz) (Subset.trans subA c_sub))
    (by rw [card_insert_of_notMem nz,sz]) mix).trans touch_le
  have lim := arcs_upper (G := G) (A := A) (W := H G W)
    (m := 1) (fun z hz => (other R (subA hz)).2)
  unfold arcs at h lim
  rw [sum_insert nz,(paired R hz).2] at h
  omega

#print axioms count_pairs
end Erdos151.Order67.G11.TriangleSeven
