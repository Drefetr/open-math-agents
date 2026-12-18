import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
The exceptional equality in Order67StrictCut.md would give this link.
The proof uses only disjoint neighbourhoods and their cardinalities.
-/
namespace Erdos151.Order67.G11.LowerDrop
open Finset SimpleGraph
open scoped Classical

variable {V : Type} (G : SimpleGraph V) (U : Finset V)
noncomputable abbrev N (x : V) := U.filter (G.Adj x)

theorem no_odd_link (tri : G.CliqueFree 3) (size : U.card = 9)
    (reg : ∀ v ∈ U, (N G U v).card = 4) : False := by
  have sub (v : V) : N G U v ⊆ U := filter_subset _ _
  have sep {x y : V} (xy : G.Adj x y) : Disjoint (N G U x) (N G U y) := by
    apply Finset.disjoint_left.mpr
    intro z a b
    exact tri _ (G.is3Clique_triple_iff.mpr ⟨xy,(mem_filter.mp a).2,(mem_filter.mp b).2⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N G U x).card by rw [reg _ hx]; decide)
  obtain ⟨yu,xy⟩ := mem_filter.mp hy
  have less : (N G U x ∪ N G U y).card < U.card := by
    rw [card_union_of_disjoint (sep xy),reg _ hx,reg _ yu,size]
    decide
  obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card less
  have many {a b : V} (ha : a ∈ U) (hb : b ∈ U)
      (ab : G.Adj a b) (az : z ∉ N G U a) (noB : z ∉ N G U b) :
      3 ≤ (N G U z ∩ N G U a).card := by
    have diff : N G U z ≠ N G U b := by
      intro eq
      have mem : a ∈ N G U b := mem_filter.mpr ⟨ha,ab.symm⟩
      rw [← eq] at mem
      exact az (mem_filter.mpr ⟨hz,(mem_filter.mp mem).2.symm⟩)
    have notsub : ¬ N G U z ⊆ N G U b :=
      fun h => diff (eq_of_subset_of_card_le h (by rw [reg _ hz,reg _ hb]))
    obtain ⟨v,hv,off⟩ := not_subset.mp notsub
    have va : v ∈ N G U a := by
      by_contra none
      have vd : z ≠ v := (mem_filter.mp hv).2.ne
      have upper := card_le_card (show {z,v} ∪ (N G U a ∪ N G U b) ⊆ U from
        union_subset (insert_subset hz (singleton_subset_iff.mpr (sub z hv))) (union_subset (sub a) (sub b)))
      have dis : Disjoint ({z,v} : Finset V) (N G U a ∪ N G U b) := by
        refine Finset.disjoint_left.mpr ?_
        intro i hi h
        rcases mem_insert.mp hi with rfl|hu
        · exact (mem_union.mp h).elim az noB
        obtain rfl := mem_singleton.mp hu
        exact (mem_union.mp h).elim none off
      rw [card_union_of_disjoint dis,card_union_of_disjoint (sep ab),reg _ ha,reg _ hb,
        card_eq_two.mpr ⟨z,v,vd,rfl⟩,size] at upper
      omega
    have both := disjoint_union_right.mpr ⟨sep (mem_filter.mp hv).2.symm,sep (mem_filter.mp va).2.symm⟩
    have bound := card_le_card (union_subset (sub v) (union_subset (sub z) (sub a)))
    rw [card_union_of_disjoint both,reg _ (sub z hv),size] at bound
    have eq := card_union_add_card_inter (N G U z) (N G U a)
    rw [reg _ hz,reg _ ha] at eq
    omega
  have A := many hx yu xy (fun h => out (mem_union_left _ h)) (fun h => out (mem_union_right _ h))
  have B := many yu hx xy.symm (fun h => out (mem_union_right _ h)) (fun h => out (mem_union_left _ h))
  have D := (sep xy).mono (inter_subset_right (s₁:=N G U z)) (inter_subset_right (s₁:=N G U z))
  have k := card_le_card (show (N G U z ∩ N G U x) ∪ (N G U z ∩ N G U y) ⊆ N G U z from
    union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint D,reg _ hz] at k
  omega

#print axioms no_odd_link
end Erdos151.Order67.G11.LowerDrop
