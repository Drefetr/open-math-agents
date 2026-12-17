import Order67G11DoubleActual
import Order67G11SevenAssembly
import Order67G11SevenRegion1
import Order67G11SevenRegion2
import Order67G11SevenRegion3
import Order67G11SevenRegion4
import Order67G11SevenRegion5
import Order67G11SevenRegion6
import Order67G11SevenRegion7
import Order67G11SevenRegion8
import Order67G11SevenRegion9
import Order67G11SevenRegion10
import Order67G11SevenRegion11
import Order67G11SevenRegion12
import Order67G11SevenRegion13
import Order67G11SevenRegion14

/-! Every range of the deficit sum has a checked certificate for
both populations. -/
namespace Erdos151.Order67.G11.Seven
open SimpleGraph Generalisation12.Luna
open scoped Classical

theorem all_checks (x : Nat) (lo : 6 ≤ x) (hi : x ≤ 7) : Checks x :=
  ⟨⟨Region1.cert,Region1.rho,Region1.zRate,Region1.valid,Region1.negative x lo hi⟩,
   ⟨Region2.cert,Region2.rho,Region2.zRate,Region2.valid,Region2.negative x lo hi⟩,
   ⟨Region3.cert,Region3.rho,Region3.zRate,Region3.valid,Region3.negative x lo hi⟩,
   ⟨Region4.cert,Region4.rho,Region4.zRate,Region4.valid,Region4.negative x lo hi⟩,
   ⟨Region5.cert,Region5.rho,Region5.zRate,Region5.valid,Region5.negative x lo hi⟩,
   ⟨Region6.cert,Region6.rho,Region6.zRate,Region6.valid,rfl,rfl,Region6.negative x lo hi⟩,
   ⟨Region7.cert,Region7.rho,Region7.zRate,Region7.valid,Region7.negative x lo hi⟩,
   ⟨Region8.cert,Region8.rho,Region8.zRate,Region8.valid,Region8.negative x lo hi⟩,
   ⟨Region9.cert,Region9.rho,Region9.zRate,Region9.valid,Region9.negative x lo hi⟩,
   ⟨Region10.cert,Region10.rho,Region10.zRate,Region10.valid,Region10.negative x lo hi⟩,
   ⟨Region11.cert,Region11.rho,Region11.zRate,Region11.valid,Region11.negative x lo hi⟩,
   ⟨Region12.cert,Region12.rho,Region12.zRate,Region12.valid,Region12.negative x lo hi⟩,
   ⟨Region13.cert,Region13.rho,Region13.zRate,Region13.valid,Region13.negative x lo hi⟩,
   ⟨Region14.cert,Region14.rho,Region14.zRate,Region14.valid,Region14.negative x lo hi⟩⟩

theorem exclude26 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (lo : 6 ≤ (Band.heavySet G).card) (hi : (Band.heavySet G).card ≤ 7) : False := by
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  exact of_checks G X h4 cap hc (Double.conditions G X h4 cap 26) (all_checks _ lo hi) rfl hi

#print axioms all_checks
#print axioms exclude26
end Erdos151.Order67.G11.Seven
