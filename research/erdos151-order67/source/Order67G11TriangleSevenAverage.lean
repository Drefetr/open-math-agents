import Order67G11TriangleSevenTargets

/-! Sum the eight deletion inequalities. Every pair of targets from
different components occurs twice, and the two possible diagonal
contributions from the square have at most one edge each. -/
namespace Erdos151.Order67.G11.TriangleSeven
open Finset SimpleGraph
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}


theorem two_arcs (h : A.card = 2) : arcs G A A ≤ 2 := by
  have e : arcs G A A ≤ A.card*1 := by
    apply arcs_upper
    intro i hi
    have sub : nb G A i ⊆ A.erase i :=
      fun _ hu => mem_erase.mpr ⟨(mem_nb.mp hu).2.ne.symm,sub_nb hu⟩
    have c := card_le_card sub
    rw [card_erase_of_mem hi,h] at c
    exact c
  omega

theorem expand_groups {D E : Finset (Fin n)} (h : Disjoint A B) (g : Disjoint D E) :
    arcs G (A ∪ B) (D ∪ E) =
      arcs G A D + arcs G A E + (arcs G B D + arcs G B E) := by
  rw [arcs_union h,arcs_comm G A,arcs_comm G B,arcs_union g,arcs_union g,
    arcs_comm G D A,arcs_comm G E A,arcs_comm G D B,arcs_comm G E B]

theorem disj_groups (U V : Bool → Finset (Fin n)) (sep : ∀ i j, Disjoint (U i) (V j)) :
    Disjoint (U false ∪ U true) (V false ∪ V true) := by
  simp only [disjoint_union_left,disjoint_union_right,sep,and_self]

theorem choice_bound (T : Targets G W) (i j k : Bool) :
    arcs G (T.X i) W + arcs G (T.Y j) W + arcs G (T.Z k) W ≤
      14 + arcs G (T.X i) (T.Y j) + arcs G (T.X i) (T.Z k) + arcs G (T.Y j) (T.Z k) := by
  have a := T.bound i j k
  have h := disjoint_union_left.mpr ⟨T.xz i k,T.yz j k⟩
  rw [arcs_expand h,arcs_expand (T.xy i j),arcs_union h,arcs_union (T.xy i j),
    arcs_union (T.xy i j),(T.sx i).2.2,(T.sy j).2.2] at a
  have := two_arcs (G := G) (T.sz k).2
  omega

set_option maxHeartbeats 800000 in
theorem average (T : Targets G W) :
    ∃ J ⊆ W, J.card = 12 ∧ 4*arcs G J W ≤ 112 + arcs G J J := by
  let U := T.X false ∪ T.X true
  let V := T.Y false ∪ T.Y true
  let D := T.Z false ∪ T.Z true
  have uv := disj_groups _ _ T.xy
  have ud := disj_groups _ _ T.xz
  have vd := disj_groups _ _ T.yz
  have h : Disjoint (U ∪ V) D := disjoint_union_left.mpr ⟨ud,vd⟩
  refine ⟨U ∪ V ∪ D,union_subset (union_subset
    (union_subset (T.sx false).1 (T.sx true).1) (union_subset (T.sy false).1 (T.sy true).1))
    (union_subset (T.sz false).1 (T.sz true).1),?_,?_⟩
  · rw [card_union_of_disjoint h,card_union_of_disjoint uv,card_union_of_disjoint T.xx,
      card_union_of_disjoint T.yy,card_union_of_disjoint T.zz,
      (T.sx false).2.1,(T.sx true).2.1,(T.sy false).2.1,(T.sy true).2.1,
      (T.sz false).2,(T.sz true).2]
  rw [arcs_expand h,arcs_expand uv,arcs_union h,arcs_union uv,arcs_union uv,
    expand_groups T.xx T.yy,expand_groups T.xx T.zz,expand_groups T.yy T.zz,
    arcs_union T.xx,arcs_union T.yy,arcs_union T.zz]
  have a := choice_bound T false false false
  have b := choice_bound T false false true
  have c := choice_bound T false true false
  have d := choice_bound T false true true
  have e := choice_bound T true false false
  have f := choice_bound T true false true
  have g := choice_bound T true true false
  have i := choice_bound T true true true
  omega

theorem impossible (R : Child G W) : False := by
  obtain ⟨T⟩ := make_targets R
  obtain ⟨J,hj,sz,bound⟩ := average T
  have fs : (H G W \ J).card = 2 := by
    rw [card_sdiff_of_subset hj,(counts22 R).2.2,sz]
  have ff := two_arcs (G := G) fs
  have deg := arcs_upper (G := G) (A := H G W \ J) (W := H G W) (m := 5)
    (fun i hi => (dg_mono h_sub).trans (R.upper i (h_sub (mem_sdiff.mp hi).1)))
  have e := arcs_split (G := G) hj
  have h := arcs_union (G := G) (W := H G W) (show Disjoint J (H G W \ J) from
    Finset.disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)
  rw [union_sdiff_of_subset hj,high_arcs R] at h
  rw [high_arcs R] at e
  omega

theorem lift8 {E : Nat} (hf : TriangleFloor.Feasible 8 27 E) : 59 ≤ E := by
  obtain ⟨t,ht,he⟩ := lifted_triangle_covered (by decide : 8 ≤ 13) hf
  change some 58 = some t at ht
  have := Option.some.inj ht
  by_contra! bad
  have ee : E = 58 := by omega
  obtain ⟨G,tri,cap,edge⟩ := hf
  have R : Row G univ 8 27 58 := by
    refine ⟨tri,fun T _ h => cap T h,by simp,?_⟩
    rw [← ee,← edge,← G.sum_degrees_eq_twice_card_edges]
    apply sum_congr rfl
    intro i _
    have eq : nb G univ i = G.neighborFinset i := by
      ext j; simp
    rw [dg,eq,card_neighborFinset_eq_degree]
  obtain ⟨V,row,upper,many⟩ := triangle_child R
  exact impossible (G := G) (W := V) ⟨row,upper,many⟩

#print axioms lift8

end Erdos151.Order67.G11.TriangleSeven
