import Order67G11DoubleActual
import Order67G11QuadAssembly
import Order67G11QuadRegion1
import Order67G11QuadRegion2
import Order67G11QuadRegion3
import Order67G11QuadRegion4
import Order67G11QuadRegion5
import Order67G11QuadRegion6
import Order67G11QuadRegion7
import Order67G11QuadRegion8

/-! Bind each alternative to its checked integer certificate. -/
namespace Erdos151.Order67.G11.Quad
open SimpleGraph Generalisation12.Luna
open scoped Classical

theorem all_checks : Checks :=
  ⟨⟨Region1.cert,Region1.rho,Region1.zRate,Region1.valid,Region1.negative⟩,
   ⟨Region2.cert,Region2.rho,Region2.zRate,Region2.valid,Region2.negative⟩,
   ⟨Region3.cert,Region3.rho,Region3.zRate,Region3.valid,Region3.negative⟩,
   ⟨Region4.cert,Region4.rho,Region4.zRate,Region4.valid,Region4.negative⟩,
   ⟨Region5.cert,Region5.rho,Region5.zRate,Region5.valid,Region5.negative⟩,
   ⟨Region6.cert,Region6.rho,Region6.valid,rfl,Region6.negative⟩,
   ⟨Region7.cert,Region7.rho,Region7.zRate,Region7.valid,Region7.negative⟩,
   ⟨Region8.cert,Region8.rho,Region8.zRate,Region8.valid,Region8.negative⟩⟩

theorem exclude26 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (he : (Band.heavySet G).card = 4) : False := by
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  exact of_checks G X h4 cap hc he (Double.conditions G X h4 cap 26) all_checks

#print axioms all_checks
#print axioms exclude26
end Erdos151.Order67.G11.Quad
