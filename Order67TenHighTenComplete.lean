import Order67TenHighTenCycleTerminal
import Order67TenHighTenGeometryWitness
import Order67TenHighTenSixSpokes

/-! Close the ordinary independence-ten case with exactly ten highs. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph

theorem Context.ten_impossible_of_spokes_le_six {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (c : Context G H) (hAlpha : G.indepNum = 10)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 6) : False := by
  obtain ⟨u, C, hu, hC, hC6, hFib5, hMiss⟩ := c.ten_six_spoke_fiber_witness hAlpha hSpoke
  exact c.ten_five_cycle_fibers_impossible hAlpha hSpoke hu hC hC6 hFib5 hMiss

theorem Context.ten_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : Context G H) (hAlpha : G.indepNum = 10) : False :=
  c.ten_impossible_of_spokes_le_six hAlpha (fun _ hv => c.ten_spokes_at_most_six hAlpha hv)

#print axioms Context.ten_impossible

end Erdos151.Order67.TenHighThirteen
