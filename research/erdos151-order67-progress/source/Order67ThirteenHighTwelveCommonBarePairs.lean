import Order67ThirteenHighTwelveAfterIsolationLowCapacity

/-! Common low witnesses force cross-incidence between two high sets. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem common_bare_pairs_cross_incidence
    (M V L : Finset (Fin 67)) (hM : M.card = 3) (hV : V.card = 5)
    (hCommon : ∀ m ∈ M, ∀ v ∈ V, ∃ l ∈ L, Bare G m l ∧ Bare G v l) :
    15 ≤ ∑ l ∈ L, bareContacts G M l * bareContacts G V l := by
  have hEach (m : Fin 67) (hm : m ∈ M) :
      5 ≤ ∑ v ∈ V, bareContacts G (L.filter (Bare G m)) v := by
    have hOne (v : Fin 67) (hv : v ∈ V) :
        1 ≤ bareContacts G (L.filter (Bare G m)) v := by
      obtain ⟨l,hl, hml,hvl⟩ := hCommon m hm v hv
      exact card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hml⟩,hvl⟩⟩
    have hh := sum_le_sum hOne
    have hConst : (∑ _v ∈ V, (1 : ℕ)) = 5 := by simp [hV]
    rw [hConst] at hh
    exact hh
  have hCross :
      (∑ m ∈ M, ∑ v ∈ V, bareContacts G (L.filter (Bare G m)) v) =
      ∑ l ∈ L, bareContacts G M l * bareContacts G V l := by
    calc
      _ = ∑ m ∈ M, ∑ l ∈ L, if Bare G m l then bareContacts G V l else 0 := by
        apply sum_congr rfl
        intro m hm
        rw [sum_bareContacts_comm V (L.filter (Bare G m)),sum_filter]
      _ = ∑ l ∈ L, ∑ m ∈ M, if Bare G m l then bareContacts G V l else 0 := by
        rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro l hl
        have hSym : M.filter (fun m => Bare G m l) = M.filter (Bare G l) := by
          ext m
          simp only [mem_filter]
          exact ⟨fun hh => ⟨hh.1,flipBare hh.2⟩,fun hh => ⟨hh.1,flipBare hh.2⟩⟩
        rw [← sum_filter,hSym,sum_const,smul_eq_mul]
        rfl
  have hSum := sum_le_sum hEach
  have hConst : (∑ _m ∈ M, (5 : ℕ)) = 15 := by simp [hM]
  rw [hConst,hCross] at hSum
  exact hSum

#print axioms common_bare_pairs_cross_incidence
end Erdos151.Order67.AfterIsolation
