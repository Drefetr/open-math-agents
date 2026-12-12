import Order67ThirteenHighTwelveCommonBarePairSum

/-! Three mutually witnessed marked rows force thirty self-cross incidences. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem three_mark_rows_self_cross_incidence
    (M L : Finset (Fin 67)) (hM : M.card = 3)
    (hRow : ∀ m ∈ M, (L.filter (Bare G m)).card = 8)
    (hCommon : ∀ m ∈ M, ∀ n ∈ M, m ≠ n → ∃ l ∈ L, Bare G m l ∧ Bare G n l) :
    30 ≤ ∑ l ∈ L, bareContacts G M l * bareContacts G M l := by
  have hEach (m : Fin 67) (hm : m ∈ M) :
      10 ≤ ∑ n ∈ M, bareContacts G (L.filter (Bare G m)) n := by
    have hErase : (M.erase m).card = 2 := by rw [card_erase_of_mem hm,hM]
    have hOne (n : Fin 67) (hn : n ∈ M.erase m) :
        1 ≤ bareContacts G (L.filter (Bare G m)) n := by
      have hnM := (mem_erase.mp hn).2
      have hmn : m ≠ n := (mem_erase.mp hn).1.symm
      obtain ⟨l,hl,hml,hnl⟩ := hCommon m hm n hnM hmn
      exact card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hml⟩,hnl⟩⟩
    have hRest := sum_le_sum hOne
    have hConst : (∑ _n ∈ M.erase m, (1 : ℕ)) = 2 := by simp [hErase]
    rw [hConst] at hRest
    have hSelf : bareContacts G (L.filter (Bare G m)) m = 8 := by
      change ((L.filter (Bare G m)).filter (Bare G m)).card = 8
      have hh : (L.filter (Bare G m)).filter (Bare G m) = L.filter (Bare G m) :=
        filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2)
      rw [hh,hRow m hm]
    have hAdd := sum_erase_add M (fun n => bareContacts G (L.filter (Bare G m)) n) hm
    omega
  have hSum := sum_le_sum hEach
  have hConst : (∑ _m ∈ M, (10 : ℕ)) = 30 := by simp [hM]
  rw [hConst,bare_pairs_cross_sum_identity] at hSum
  exact hSum

#print axioms three_mark_rows_self_cross_incidence
end Erdos151.Order67.AfterIsolation
