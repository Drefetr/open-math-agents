import Order67ThirteenHighTwelveCommonBarePairs

/-! Double counting bare common-neighbor pairs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem bare_pairs_cross_sum_identity (M V L : Finset (Fin 67)) :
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

#print axioms bare_pairs_cross_sum_identity
end Erdos151.Order67.AfterIsolation
