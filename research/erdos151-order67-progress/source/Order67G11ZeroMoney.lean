import Order67G11ZeroPrices6
import Order67G11ZeroPrices7
import Order67G11ZeroPrices8

/-! Every catalogue position has a passing entry for that exact code. -/
namespace Erdos151.Order67.G11.ZeroCover

theorem paid_entry {n c : Nat} (lo : 6 ≤ n) (hi : n ≤ 8) (mem : c ∈ ZeroAtlas.catalog n) :
    ∃ e : Entry n, e.code = c ∧ e.passes = true := by
  have aux {k : Nat} (R : List (Entry k)) (same : R.map Entry.code = ZeroAtlas.catalog k)
      (ok : R.all Entry.passes = true) (m : c ∈ ZeroAtlas.catalog k) :
      ∃ e : Entry k, e.code = c ∧ e.passes = true := by
    rw [← same] at m
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    exact ⟨e,rfl,List.all_eq_true.mp ok e he⟩
  rcases (show n = 6 ∨ n = 7 ∨ n = 8 by omega) with rfl|rfl|rfl
  · exact aux Size6.rows Size6.covered Size6.verified mem
  · exact aux Size7.rows Size7.covered Size7.verified mem
  · exact aux Size8.rows Size8.covered Size8.verified mem

#print axioms paid_entry
end Erdos151.Order67.G11.ZeroCover
