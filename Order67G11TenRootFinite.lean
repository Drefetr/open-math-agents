import Order67G11TenRootFiniteSound
import Order67G11TenRootFinite6
import Order67G11TenRootFinite7
import Order67G11TenRootFinite8

/-! Every link in the certified zero-contact catalogue meets the
degree-ten costs, incidence counts and local degree requirements. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open ZeroCover

private theorem by_catalogue {n : Nat} (lo : 6 ≤ n) (hi : n ≤ 8)
    (entries : List (Finite.Cert n))
    (catalogue : entries.map Finite.Cert.code = ZeroAtlas.catalog n)
    (verified : entries.all Finite.Cert.valid = true) :
    ∀ c ∈ ZeroAtlas.catalog n, ∀ D : Data n, D.Valid (adj n c) → Bounds D (adj n c) := by
  rw [← catalogue]
  intro c hc D good
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  exact Finite.sound lo hi p (List.all_eq_true.mp verified p hp) good

theorem tested : Tested := by
  intro n lo hi
  interval_cases n
  · exact by_catalogue lo hi _ Finite.Size6.covered Finite.Size6.verified
  · exact by_catalogue lo hi _ Finite.Size7.covered Finite.Size7.verified
  · exact by_catalogue lo hi _ Finite.Size8.covered Finite.Size8.verified

#print axioms tested
end Erdos151.Order67.G11.PureAnchor.Ten
