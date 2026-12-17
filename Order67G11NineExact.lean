import Order67G11DoubleActual
import Order67G11NineAssembly
import Order67G11NineRegion1
import Order67G11NineRegion2
import Order67G11NineRegion3
import Order67G11NineRegion4
import Order67G11NineRegion5
import Order67G11NineRegion6
import Order67G11NineRegion7
import Order67G11NineRegion8
import Order67G11NineRegion9
import Order67G11NineRegion10
import Order67G11NineRegion11
import Order67G11NineRegion12
import Order67G11NineRegion13
import Order67G11NineRegion14
import Order67G11NineRegion15
import Order67G11NineRegion16
import Order67G11NineRegion17
import Order67G11NineRegion18
import Order67G11NineRegion19
import Order67G11NineRegion20
import Order67G11NineRegion21
import Order67G11NineRegion22
import Order67G11NineRegion23
import Order67G11NineRegion24
import Order67G11NineRegion25

/-! Nine heavy vertices. Each interval in the deficit sum is
covered separately for all alternatives. -/
namespace Erdos151.Order67.G11.Nine
open SimpleGraph Generalisation12.Luna G11Core Frontier.Transfer
open scoped Classical

theorem all_checks : Checks 9 :=
  ⟨⟨Region1.cert,Region1.rho,Region1.zRate,Region1.lam4,Region1.lam5,
      Region1.valid,Region1.negative⟩,
   ⟨Region2.cert,Region2.rho,Region2.zRate,Region2.lam4,Region2.lam5,
      Region2.valid,Region2.negative⟩,
   ⟨Region3.cert,Region3.rho,Region3.zRate,Region3.lam4,Region3.lam5,
      Region3.valid,Region3.negative⟩,
   ⟨Region4.cert,Region4.rho,Region4.zRate,Region4.lam4,Region4.lam5,
      Region4.valid,Region4.negative⟩,
   ⟨Region5.cert,Region5.rho,Region5.zRate,Region5.lam4,Region5.lam5,
      Region5.valid,Region5.negative⟩,
   ⟨Region6.cert,Region6.rho,Region6.zRate,Region6.lam4,Region6.lam5,
      Region6.valid,Region6.negative⟩,
   ⟨Region7.cert,Region7.rho,Region7.zRate,Region7.valid,rfl,rfl,Region7.negative⟩,
   ⟨Region8.cert,Region8.rho,Region8.zRate,Region8.lam4,Region8.lam5,
      Region8.valid,Region8.negative⟩,
   ⟨Region9.cert,Region9.rho,Region9.zRate,Region9.lam4,Region9.lam5,
      Region9.valid,Region9.negative⟩,
   ⟨Region10.cert,Region10.rho,Region10.zRate,Region10.lam4,Region10.lam5,
      Region10.valid,Region10.negative⟩,
   ⟨Region11.cert,Region11.rho,Region11.zRate,Region11.lam4,Region11.lam5,
      Region11.valid,Region11.negative⟩,
   ⟨Region12.cert,Region12.rho,Region12.zRate,Region12.lam4,Region12.lam5,
      Region12.valid,Region12.negative⟩,
   ⟨Region13.cert,Region13.rho,Region13.zRate,Region13.lam4,Region13.lam5,
      Region13.valid,Region13.negative⟩,
   ⟨Region14.cert,Region14.rho,Region14.zRate,Region14.lam4,Region14.lam5,
      Region14.valid,Region14.negative⟩,
   ⟨Region15.cert,Region15.rho,Region15.zRate,Region15.lam4,Region15.lam5,
      Region15.valid,Region15.negative⟩,
   ⟨Region16.cert,Region16.rho,Region16.zRate,Region16.lam4,Region16.lam5,
      Region16.valid,Region16.negative⟩,
   ⟨Region17.cert,Region17.rho,Region17.zRate,Region17.lam4,Region17.lam5,
      Region17.valid,Region17.negative⟩,
   ⟨Region18.cert,Region18.rho,Region18.zRate,Region18.lam4,Region18.lam5,
      Region18.valid,Region18.negative⟩,
   ⟨Region19.cert,Region19.rho,Region19.zRate,Region19.lam4,Region19.lam5,
      Region19.valid,Region19.negative⟩,
   ⟨Region20.cert,Region20.rho,Region20.zRate,Region20.lam4,Region20.lam5,
      Region20.valid,Region20.negative⟩,
   ⟨Region21.cert,Region21.rho,Region21.zRate,Region21.lam4,Region21.lam5,
      Region21.valid,Region21.negative⟩,
   ⟨Region22.cert,Region22.rho,Region22.zRate,Region22.lam4,Region22.lam5,
      Region22.valid,Region22.negative⟩,
   ⟨Region23.cert,Region23.rho,Region23.zRate,Region23.lam4,Region23.lam5,
      Region23.valid,Region23.negative⟩,
   ⟨Region24.cert,Region24.rho,Region24.zRate,Region24.valid,rfl,rfl,Region24.negative⟩,
   ⟨Region25.cert,Region25.rho,Region25.zRate,Region25.valid,rfl,rfl,Region25.negative⟩⟩

theorem exclude26 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (he : (Band.heavySet G).card = 9) : False := by
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  exact of_checks G X h4 cap hc (Double.conditions G X h4 cap 26) all_checks he le_rfl
    (Third.included X (fun v => stars_of_three (X v)))
    (colour_book h4 cap X hc (by omega))

#print axioms all_checks
#print axioms exclude26
end Erdos151.Order67.G11.Nine
