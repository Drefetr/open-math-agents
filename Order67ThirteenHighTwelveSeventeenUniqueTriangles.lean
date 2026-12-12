import Order67ThirteenHighTwelveSeventeenDegreeFourRoot
import Order67ThirteenHighTwelveSeventeenBareNeighbourUnion

/-! Any degree-five nonneighbour of a degree-four vertex in the reservoir belongs
to exactly one ordinary triangle. -/
namespace Erdos151.Order67.SafeFiveSeventeen
open Finset SimpleGraph
open scoped Classical

variable {B : SimpleGraph (Fin 17)} {v y z : Fin 17}

theorem triangle_of_nonbare_edge (ha : B.Adj y z) (hn : ¬ Bare B y z) :
    ∃ T : Finset (Fin 17), B.IsNClique 3 T ∧ y ∈ T ∧ z ∈ T := by
  classical
  obtain ⟨w,hwy,hwz⟩ : ∃ w, B.Adj w y ∧ B.Adj w z := by
    by_contra h
    exact hn ⟨ha,h⟩
  exact ⟨{y,z,w},is3Clique_iff.mpr ⟨y,z,w,ha,hwy.symm,hwz.symm,rfl⟩,by simp,by simp⟩

theorem triangle_edge_not_bare {T : Finset (Fin 17)} (hT : B.IsNClique 3 T)
    (hy : y ∈ T) (hz : z ∈ T) (hyz : y ≠ z) : ¬ Bare B y z := by
  classical
  have hp : ({y,z} : Finset (Fin 17)).card = 2 := by simp [hyz]
  have hOut : ¬ T ⊆ {y,z} := by
    intro h
    have hh := card_le_card h
    rw [hT.2,hp] at hh
    omega
  obtain ⟨w,hw,hb⟩ := not_subset.mp hOut
  have hwy : w ≠ y := fun he => hb (he ▸ mem_insert_self _ _)
  have hwz : w ≠ z := fun he => hb (he ▸ mem_insert_of_mem (mem_singleton_self _))
  exact fun h => h.2 ⟨w,hT.1 hw hy hwy,hT.1 hw hz hwz⟩

theorem unique_triangle_off_isolate (h : SafeFiveSeventeen B) (h4 : B.degree v = 4)
    (hvy : v ≠ y) (hn : ¬ B.Adj v y) (h5 : B.degree y = 5) :
    ∃! T : Finset (Fin 17), B.IsNClique 3 T ∧ y ∈ T := by
  classical
  let N := B.neighborFinset y
  let P := N.filter (fun z => ¬ Bare B y z)
  have hN : N.card = 5 := (B.card_neighborFinset_eq_degree y).trans h5
  have hBare := AfterIsolation.seventeen_nonadjacent_bare_neighbor_union h.fourFree
    (D := univ) (fun T _ => h.safe T) (by simp) (mem_univ v) (mem_univ y) hvy hn
  have hEmpty : (univ.filter (Bare B v)) = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun z hz => h.degree_four_has_no_bare_edges h4 z (mem_filter.mp hz).2)
  rw [hEmpty,empty_union] at hBare
  have hF : N.filter (Bare B y) = univ.filter (Bare B y) := by
    ext z
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun hb => ⟨(B.mem_neighborFinset _ _).mpr hb.1,hb⟩⟩
  have hPart := card_filter_add_card_filter_not (s := N) (p := Bare B y)
  change (N.filter (Bare B y)).card + P.card = N.card at hPart
  rw [hF] at hPart
  have hCap : P.card ≤ 2 := by omega
  have hNInd : ¬ B.IsIndepSet N := fun hI => by have := h.independent_le_four hI; omega
  obtain ⟨a,ha,b,hb,hab⟩ : ∃ a ∈ N, ∃ b ∈ N, B.Adj a b := by
    by_contra! hNone
    exact hNInd (fun _ ha _ hb _ => hNone _ ha _ hb)
  have hT : B.IsNClique 3 ({y,a,b} : Finset (Fin 17)) :=
    is3Clique_iff.mpr ⟨y,a,b,(B.mem_neighborFinset _ _).mp ha,(B.mem_neighborFinset _ _).mp hb,hab,rfl⟩
  have hAll (T : Finset (Fin 17)) (ht : B.IsNClique 3 T) (hy : y ∈ T) : T ⊆ insert y P := by
    intro z hz
    by_cases he : z = y
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨(B.mem_neighborFinset _ _).mpr (ht.1 hy hz (Ne.symm he)),
        triangle_edge_not_bare ht hy hz (Ne.symm he)⟩)
  have hSize := card_insert_le y P
  have hEq (T : Finset (Fin 17)) (ht : B.IsNClique 3 T) (hy : y ∈ T) : T = insert y P :=
    eq_of_subset_of_card_le (hAll T ht hy) (by rw [ht.2]; omega)
  refine ⟨{y,a,b},⟨hT,by simp⟩,?_⟩
  intro U hu
  exact (hEq U hu.1 hu.2).trans (hEq _ hT (by simp)).symm

#print axioms triangle_of_nonbare_edge
#print axioms triangle_edge_not_bare
#print axioms unique_triangle_off_isolate
end Erdos151.Order67.SafeFiveSeventeen
