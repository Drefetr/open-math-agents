import Order67ThirteenHighTwelveLocalEndpoint

/-! The two-mark support has exactly 58 marked-to-low bare incidences. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem two_mark_support_spoke_demand
    (e : LocalEndpoint.Endpoint G H I) (hWidth : e.width = 8) (hk : e.markCount = 2)
    (hQ : ∀ y ∈ (e.J ∩ H) \ e.marks, spokes G H y = 7) :
    (∑ y ∈ e.J ∩ H, spokes G H y) = 58 := by
  let S := e.J ∩ H
  let M := e.J ∩ e.marks
  let T := S \ M
  have hM : M ⊆ S := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hT6 : T.card = 6 := by
    change (S \ M).card = 6
    rw [card_sdiff_of_subset hM]
    change e.width - e.markCount = 6
    omega
  have hTsub : T ⊆ (e.J ∩ H) \ e.marks := by
    intro x hx
    obtain ⟨hxS,hxM⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hxS,?_⟩
    intro hxU
    exact hxM (mem_inter.mpr ⟨(mem_inter.mp hxS).1,hxU⟩)
  have hSumT : (∑ x ∈ T, spokes G H x) = 42 := by
    calc
      (∑ x ∈ T, spokes G H x) = ∑ _x ∈ T, (7 : ℕ) := sum_congr rfl (fun x hx => hQ x (hTsub hx))
      _ = 42 := by rw [sum_const,smul_eq_mul,hT6]
  have hSumM : (∑ x ∈ M, spokes G H x) = 16 := by
    calc
      (∑ x ∈ M, spokes G H x) = ∑ _x ∈ M, (8 : ℕ) := sum_congr rfl (fun x hx => (mem_filter.mp (mem_inter.mp hx).2).2)
      _ = 16 := by rw [sum_const,smul_eq_mul,show M.card = 2 from hk]
  have hPart := sum_sdiff (f := spokes G H) hM
  change (∑ x ∈ T, spokes G H x) + (∑ x ∈ M, spokes G H x) = ∑ x ∈ S, spokes G H x at hPart
  change (∑ x ∈ S, spokes G H x) = 58
  omega

#print axioms two_mark_support_spoke_demand
end Erdos151.Order67.AfterIsolation
