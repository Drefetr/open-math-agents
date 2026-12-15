import Order67G11TriangleTwelveCases

/-! Propagate equality from a tight eight through its neighbourhood.
A non-tight eight would force a disjoint union of at least twelve
non-tight eights, while the two-step count allows at most nine. -/
namespace Erdos151.Order67.G11.TriangleTwelve
open Finset SimpleGraph TriangleSeven
open scoped Classical

variable {n s q E : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}


noncomputable def lowSet (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :=
  W.filter fun v => dg G W v = 8
noncomputable def badSet (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :=
  (lowSet G W).filter fun v => ¬Good G W v

theorem low_count (R : Row G W 12 57 239) (x : Fin n) :
    dg G (lowSet G W) x + weight G W x = 9 * dg G W x := by
  have h := sum_congr (rfl : nb G W x = nb G W x) (fun v hv =>
    show (if dg G W v = 8 then 1 else 0) + dg G W v = 9 by
      have := degrees57 R (sub_nb hv)
      split <;> omega)
  rw [sum_add_distrib,← dg_filter,sum_const,smul_eq_mul,mul_comm] at h
  exact h

theorem good_neighbour (R : Row G W 12 57 239) (hx : x ∈ W) (p : Good G W x)
    (hy : y ∈ nb G W x) : weight G W y + 13 = 10*dg G W y :=
  (good_count R hx p (fun _ hz => below12 R (sub_nb hz))).1 y hy

theorem good_avoids (R : Row G W 12 57 239) (hx : x ∈ W) (p : Good G W x)
    (hy : y ∈ badSet G W) : y ∈ rest G W x := by
  obtain ⟨a,no⟩ := mem_filter.mp hy
  obtain ⟨yw,d⟩ := mem_filter.mp a
  refine mem_rest.mpr ⟨yw,fun e => no (e ▸ p),fun xy => no ⟨d,?_⟩⟩
  have := good_neighbour R hx p (mem_nb.mpr ⟨yw,xy⟩)
  omega

theorem few_bad (R : Row G W 12 57 239) : (badSet G W).card ≤ 9 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (W.filter (Good G W)).card from
    lt_of_lt_of_le (by decide) (many_good R))
  obtain ⟨xw,g⟩ := mem_filter.mp hx
  let N := nb G W x
  let B := badSet G W
  have paths (v) (hv : v ∈ B) : dg G N v = 1 := by
    have ev := (mem_filter.mp (mem_filter.mp hv).1).2
    have step := (good_count R xw g (fun _ hz => below12 R (sub_nb hz))).2
      v (good_avoids R xw g hv)
    exact (step.resolve_right (by omega)).2
  have count : arcs G N B = B.card := by
    rw [arcs_comm,arcs,sum_congr (rfl : B=B) paths,sum_const,smul_eq_mul,mul_one]
  have bd (y) (hy : y ∈ N) : dg G B y + 24 ≤ 3*dg G W y := by
    have eq := good_neighbour R xw g hy
    rcases degrees57 R (sub_nb hy) with dy|dy
    · have py : Good G W y := ⟨dy,by omega⟩
      have zero : dg G B y = 0 := by
        by_contra! pos
        obtain ⟨z,hz,yz⟩ := dg_pos.mp (Nat.pos_of_ne_zero pos)
        exact (mem_rest.mp (good_avoids R (sub_nb hy) py hz)).2.2 yz
      omega
    have no : x ∉ B := fun h => (mem_filter.mp h).2 g
    have sub : insert x (nb G B y) ⊆ nb G (lowSet G W) y := by
      apply insert_subset (mem_nb.mpr ⟨mem_filter.mpr ⟨xw,g.1⟩,(mem_nb.mp hy).2.symm⟩)
      exact filter_subset_filter _ (filter_subset _ _)
    have a := card_le_card sub
    rw [card_insert_of_notMem (fun h => no (sub_nb h))] at a
    change dg G B y + 1 ≤ dg G (lowSet G W) y at a
    have := low_count R y
    omega
  have up := sum_le_sum bd
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at up
  change arcs G N B + N.card*24 ≤ 3*weight G W x at up
  rw [count,show N.card = 8 from g.1,g.2] at up
  exact show B.card ≤ 9 by omega

theorem no_bad (R : Row G W 12 57 239) (hx : x ∈ W) (dx : dg G W x = 8) : Good G W x := by
  let B := badSet G W
  have many (v) (hv : v ∈ B) : 6 ≤ dg G B v := by
    obtain ⟨hm,no⟩ := mem_filter.mp hv
    obtain ⟨vw,d⟩ := mem_filter.mp hm
    have q := (cases57 R vw).2.1 (by omega)
    have sub : nb G (lowSet G W) v ⊆ nb G B v := by
      intro u hu
      obtain ⟨l,vu⟩ := mem_nb.mp hu
      exact mem_nb.mpr ⟨mem_filter.mpr ⟨l,fun p =>
        (mem_rest.mp (good_avoids R (mem_filter.mp l).1 p hv)).2.2 vu.symm⟩,vu⟩
    have b : dg G (lowSet G W) v ≤ dg G B v := card_le_card sub
    have low := low_count R v
    have ne : weight G W v ≠ 67 := fun e => no ⟨d,e⟩
    omega
  by_contra no
  have xb : x ∈ B := mem_filter.mpr ⟨mem_filter.mpr ⟨hx,dx⟩,no⟩
  have nx := many x xb
  obtain ⟨y,yb,xy⟩ := dg_pos.mp (show 0 < dg G B x by omega)
  have ny := many y yb
  have dis : Disjoint (nb G B x) (nb G B y) := by
    refine disjoint_left.mpr fun z a b => ?_
    exact R.tri _ (is3Clique_triple_iff.mpr ⟨xy,(mem_nb.mp a).2,(mem_nb.mp b).2⟩)
  have card := (card_le_card (show nb G B x ∪ nb G B y ⊆ B from union_subset sub_nb sub_nb)).trans
    (few_bad R)
  rw [card_union_of_disjoint dis] at card
  change dg G B x + dg G B y ≤ 9 at card
  omega

theorem impossible57 (R : Row G W 12 57 239) : False := by
  have none (v) (hv : v ∈ W) : penalty 7 59 G W v = 0 := by
    unfold penalty
    rcases degrees57 R hv with d|d
    · rw [d,(no_bad R hv d).2]
    have high := (cases57 R hv).2.1 (by omega)
    have l := low_count R v
    obtain ⟨x,hx,vx⟩ := dg_pos.mp (show 0 < dg G (lowSet G W) v by omega)
    obtain ⟨xw,dx⟩ := mem_filter.mp hx
    have := good_neighbour R xw (no_bad R xw dx) (mem_nb.mpr ⟨hv,vx.symm⟩)
    rw [d,show weight G W v = 77 by omega]
  have h := penalty17 R
  rw [sum_eq_zero none] at h
  omega

#print axioms impossible57
end Erdos151.Order67.G11.TriangleTwelve
