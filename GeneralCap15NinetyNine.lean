import GeneralComparison49
import GeneralCap15Direct

/-!
# A safe 16-set from order 99

The extra edge at order 49 propagates to a floor of 533 at
order 84. In a triangle-free comparison on 99 vertices, the
neighbourhood of each deficient vertex would have to contain
more than half the total degree deficit. Two adjacent deficient
vertices have disjoint neighbourhoods.
-/
namespace Erdos151.GeneralLower.PaidDeletion

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open GeneralAllowance Erdos151.Order67
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

namespace Deficiency

open Direct15

def improved11 (m : ℕ) := if m = 49 then 182 else
  ComparisonFloors.val ComparisonFloors.core11 m

def improved12 (m : ℕ) := if m = 59 then 263 else
  ComparisonFloors.val ComparisonFloors.core12 (min m 67)

def improved13 (m : ℕ) := if m = 70 then 367 else CoreBand.core13Floor m
def improved14 (m : ℕ) := if m = 84 then 533 else child14 m

theorem valid11 {m : ℕ} (le : m ≤ 67) :
    ComparisonEdgeFloor (N := n) 11 m (improved11 m) := by
  unfold improved11
  split
  · subst m
    exact floor49
  exact ComparisonEdgeFloor.relabel
    (comparisonEdgeFloor_at_67 (ComparisonFloors.validCore11 m)) le

set_option maxRecDepth 4000 in
theorem floor59 : ComparisonEdgeFloor (N := n) 12 59 263 :=
  floor_of_line (C := 12) (m := 59) (row := (263,7,200)) (child := improved11)
    (by decide +kernel) (fun _ _ _ => valid11 (by omega))

theorem valid12 (m : ℕ) : ComparisonEdgeFloor (N := n) 12 m (improved12 m) := by
  unfold improved12
  split
  · subst m
    exact floor59
  exact comparisonEdgeFloor_lift_order (min_le_left m 67)
    (ComparisonEdgeFloor.relabel
      (comparisonEdgeFloor_at_67 (ComparisonFloors.validCore12 (min m 67))) (min_le_right m 67))

set_option maxRecDepth 4000 in
theorem floor70 : ComparisonEdgeFloor (N := n) 13 70 367 :=
  floor_of_line (C := 13) (m := 70) (row := (367,7,293)) (child := improved12)
    (by decide +kernel) (fun _ _ _ => valid12 _)

theorem valid13 (m : ℕ) : ComparisonEdgeFloor (N := n) 13 m (improved13 m) := by
  unfold improved13
  split
  · subst m
    exact floor70
  exact CoreBand.core13Floor_valid _

set_option maxRecDepth 4000 in
theorem floor84 : ComparisonEdgeFloor (N := n) 14 84 533 :=
  floor_of_line (C := 14) (m := 84) (row := (533,11,393)) (child := improved13)
    (by decide +kernel) (fun _ _ _ => valid13 _)

theorem valid14 {m : ℕ} (lo : 69 ≤ m) :
    ComparisonEdgeFloor (N := n) 14 m (improved14 m) := by
  unfold improved14
  split
  · subst m
    exact floor84
  exact child14_valid lo

/-- When mC is odd at least one vertex has positive deficit C−d.
The closed-neighbourhood bound forces an adjacent pair with more
than the available total deficit in their two neighbourhoods. -/
theorem odd_impossible {C m f : ℕ} {b : ℕ → ℕ}
    (odd : ((m : ℤ)*C) % 2 = 1)
    (child : ∀ d, d ≤ C → d < m →
      ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (b d))
    (strict : ∀ d, d < C → d < m →
      (m : ℤ)*C < 2*((d : ℤ)*C + b d)) :
    ComparisonEdgeFloor (N := n) C m f := by
  intro S F size tf supp cap
  let p : Comparison F S C := ⟨tf,supp,cap⟩
  let w := gaps F C
  have nonneg (x) (hx : x ∈ S) : 0 ≤ w x := by
    have le := (comparison_closed_charge size tf supp cap hx child).1
    unfold w gaps
    omega
  have total := p.total C
  rw [size] at total
  change ∑ y ∈ S, w y = _ at total
  have pos : 0 < ∑ y ∈ S, w y := by
    have := sum_nonneg nonneg
    omega
  have find (T : Finset (Fin n)) (h : 0 < ∑ y ∈ T, w y) :
      ∃ y ∈ T, 0 < w y := by
    by_contra! fail
    exact h.not_ge (sum_nonpos fail)
  have more (x) (hx : x ∈ S) (deficit : 0 < w x) :
      (∑ y ∈ S, w y) < 2 * ∑ y ∈ neighbours F S x, w y := by
    obtain ⟨_,lt,charge⟩ := comparison_closed_charge size tf supp cap hx child
    have cut := strict (graphDegree F x) (by unfold w gaps at deficit; omega) lt
    have row := p.row x C
    change ∑ y ∈ neighbours F S x, w y = _ at row
    omega
  obtain ⟨x,hx,dx⟩ := find _ pos
  have left := more x hx dx
  obtain ⟨y,hy,dy⟩ := find (neighbours F S x) (by omega)
  have right := more y (mem_filter.mp hy).1 dy
  have dis : Disjoint (neighbours F S x) (neighbours F S y) := by
    apply disjoint_left.mpr
    intro z a b
    exact tf {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨p.adj.mp hy,p.adj.mp a,p.adj.mp b⟩)
  have sub : neighbours F S x ∪ neighbours F S y ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have both := sum_le_sum_of_subset_of_nonneg sub (fun z hz _ => nonneg z hz)
  rw [sum_union dis] at both
  omega

set_option maxRecDepth 4000 in
theorem impossible99 (f : ℕ) : ComparisonEdgeFloor (N := n) 15 99 f := by
  have line : ((List.range 15).all fun d =>
      decide ((99 : ℤ)*15 < 2*((d : ℤ)*15 + improved14 (99-d-1)))) = true := by decide +kernel
  apply odd_impossible (b := fun d => improved14 (99-d-1)) (by decide)
  · exact fun _ _ _ => valid14 (by omega)
  · exact fun d hd _ => of_decide_eq_true (List.all_eq_true.mp line d (List.mem_range.mpr hd))

end Deficiency

theorem indep_sixteen_of_99_le (lo : 99 ≤ n) (tf : G.CliqueFree 3) :
    ∃ T, G.IsNIndepSet 16 T := by
  by_contra bad
  have impossible := comparisonEdgeFloor_lift_order lo
    (Deficiency.impossible99 (n := n) (G.edgeFinset.card+1))
  have high := impossible univ G (by simp) tf (fun {_ _} _ => ⟨mem_univ _,mem_univ _⟩) (by
    intro S _ ind
    by_contra! large
    obtain ⟨T,sub,card⟩ := exists_subset_card_eq (show 16 ≤ S.card by omega)
    exact bad ⟨T,fun {_} hx {_} hy ne => ind (sub hx) (sub hy) ne,card⟩)
  omega

theorem sixteen_le_H_of_99_le (lo : 99 ≤ n) : 16 ≤ Erdos151.H n := by
  unfold Erdos151.H
  refine le_csSup ⟨n,?_⟩ (show ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
    ∃ s, F.IsNIndepSet 16 s from fun _ tf => indep_sixteen_of_99_le lo tf)
  intro k hk
  obtain ⟨s,h⟩ := hk ⊥ (SimpleGraph.cliqueFree_bot (by decide : 2 ≤ 3))
  simpa [h.card_eq] using card_le_univ s

theorem no_cap15_of_99_le (lo : 99 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 15 := by
  intro cap
  obtain ⟨S,card,safe⟩ := safe_of_colourable (colourable_of_cap15 (by omega) h4 cap)
  have few := (graphCap_iff_order67Cap G 15).mp cap S safe
  have large := sixteen_le_H_of_99_le lo
  omega

theorem safe_sixteen_of_99_le (lo : 99 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S, 16 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  simpa only [min_eq_left (sixteen_le_H_of_99_le lo)] using
    safe_min_sixteen (by omega : 95 ≤ n) h4

theorem transversal_sixteen_of_99_le (lo : 99 ≤ n) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 16 := by
  simpa only [min_eq_left (sixteen_le_H_of_99_le lo)] using
    transversal_min_sixteen (by omega : 95 ≤ n) h4

end Erdos151.GeneralLower.PaidDeletion
