import Order67NineHighNine
import Order67NineHighCut
import Order67NineHighTripleAvoidance
import Order67TriangleFreeAtlasNineComplete

/-! Close ordinary independence nine with exactly nine high vertices. -/
namespace Erdos151.Order67

open Finset SimpleGraph

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
open Classical in
theorem nine_highs_independence_nine_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 9) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ x ∈ H, 6 ≤ bareDegree G x) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5) : False := by
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hSpokes := six_low_spokes_at_independence_nine_of_at_most_ten_highs hG hNo14
    (by omega : H.card ≤ 10) hAlpha hLow
  have hFloor (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2 :=
    effective_floor_at_local_nine hG hNo14 hI (ordinary_local_of_maximum_independent hI (by omega)) hI9
  have hGrade := nine_highs_bare_degree_le_seven_of_six_low_spokes hG hH hAlpha hDegree hLow hSpokes hFloor
  have hTriple (A C : Finset (Fin 67)) (p : Fin 67) (hAH : A ⊆ H) (hA3 : A.card = 3)
      (hpA : p ∈ A) (hC6 : C.card = 6) (hCL : C ⊆ univ \ H)
      (hBare : ∀ a ∈ C, Bare G p a) :
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ Disjoint I A := by
    have hErase : (A.erase p).card = 2 := by rw [card_erase_of_mem hpA, hA3]
    obtain ⟨v, w, hvw, hPair⟩ := card_eq_two.mp hErase
    have hvErase : v ∈ A.erase p := by rw [hPair]; exact mem_insert_self _ _
    have hwErase : w ∈ A.erase p := by rw [hPair]; exact mem_insert_of_mem (mem_singleton_self _)
    have hpv := (ne_of_mem_erase hvErase).symm
    have hpw := (ne_of_mem_erase hwErase).symm
    have hpH := hAH hpA
    have hvH := hAH (mem_of_mem_erase hvErase)
    have hwH := hAH (mem_of_mem_erase hwErase)
    have hAEq : A = insert p {v, w} := by rw [← hPair, insert_erase hpA]
    obtain ⟨I, hI, hI9, hpI, hvI, hwI⟩ :=
      nine_high_triple_avoidable_from_six_low_neighbors hG hDegree H hH ⟨fun x _ => hGrade x, hLow⟩
        hFloor p v w hpH hvH hwH hpv hpw hvw C hC6 hCL hBare
    refine ⟨I, hI, hI9, disjoint_left.mpr ?_⟩
    intro x hxI hxA
    rw [hAEq] at hxA
    rcases mem_insert.mp hxA with rfl | hxPair
    · exact hpI hxI
    · rcases mem_insert.mp hxPair with rfl | hw
      · exact hvI hxI
      · exact hwI ((mem_singleton.mp hw) ▸ hxI)
  obtain ⟨i, c, hProfile⟩ := nine_highs_profile_at_independence_nine hG hNo14 hH hAlpha hHigh hLow
    every_triangle_free_fin9_is_atlas_representative hTriple
  exact nine_high_atlas_projected_profile_impossible i c hProfile

#print axioms nine_highs_independence_nine_impossible

end Erdos151.Order67
