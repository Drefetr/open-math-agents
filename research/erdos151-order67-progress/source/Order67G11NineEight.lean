import Order67G11NineExact

/-! Reuse the Nine certificate at heavy population eight. -/
namespace Erdos151.Order67.G11.Nine
open SimpleGraph Generalisation12.Luna G11Core Frontier.Transfer
open scoped Classical

theorem all_checks_eight : Checks 8 :=
  ⟨⟨Region1.cert,Region1.rho,Region1.zRate,Region1.lam4,Region1.lam5,
      Region1.valid,by decide +kernel⟩,
   ⟨Region2.cert,Region2.rho,Region2.zRate,Region2.lam4,Region2.lam5,
      Region2.valid,by decide +kernel⟩,
   ⟨Region3.cert,Region3.rho,Region3.zRate,Region3.lam4,Region3.lam5,
      Region3.valid,by decide +kernel⟩,
   ⟨Region4.cert,Region4.rho,Region4.zRate,Region4.lam4,Region4.lam5,
      Region4.valid,by decide +kernel⟩,
   ⟨Region5.cert,Region5.rho,Region5.zRate,Region5.lam4,Region5.lam5,
      Region5.valid,by decide +kernel⟩,
   ⟨Region6.cert,Region6.rho,Region6.zRate,Region6.lam4,Region6.lam5,
      Region6.valid,by decide +kernel⟩,
   ⟨Region7.cert,Region7.rho,Region7.zRate,Region7.valid,rfl,rfl,by decide +kernel⟩,
   ⟨Region8.cert,Region8.rho,Region8.zRate,Region8.lam4,Region8.lam5,
      Region8.valid,by decide +kernel⟩,
   ⟨Region9.cert,Region9.rho,Region9.zRate,Region9.lam4,Region9.lam5,
      Region9.valid,by decide +kernel⟩,
   ⟨Region10.cert,Region10.rho,Region10.zRate,Region10.lam4,Region10.lam5,
      Region10.valid,by decide +kernel⟩,
   ⟨Region11.cert,Region11.rho,Region11.zRate,Region11.lam4,Region11.lam5,
      Region11.valid,by decide +kernel⟩,
   ⟨Region12.cert,Region12.rho,Region12.zRate,Region12.lam4,Region12.lam5,
      Region12.valid,by decide +kernel⟩,
   ⟨Region13.cert,Region13.rho,Region13.zRate,Region13.lam4,Region13.lam5,
      Region13.valid,by decide +kernel⟩,
   ⟨Region14.cert,Region14.rho,Region14.zRate,Region14.lam4,Region14.lam5,
      Region14.valid,by decide +kernel⟩,
   ⟨Region15.cert,Region15.rho,Region15.zRate,Region15.lam4,Region15.lam5,
      Region15.valid,by decide +kernel⟩,
   ⟨Region16.cert,Region16.rho,Region16.zRate,Region16.lam4,Region16.lam5,
      Region16.valid,by decide +kernel⟩,
   ⟨Region17.cert,Region17.rho,Region17.zRate,Region17.lam4,Region17.lam5,
      Region17.valid,by decide +kernel⟩,
   ⟨Region18.cert,Region18.rho,Region18.zRate,Region18.lam4,Region18.lam5,
      Region18.valid,by decide +kernel⟩,
   ⟨Region19.cert,Region19.rho,Region19.zRate,Region19.lam4,Region19.lam5,
      Region19.valid,by decide +kernel⟩,
   ⟨Region20.cert,Region20.rho,Region20.zRate,Region20.lam4,Region20.lam5,
      Region20.valid,by decide +kernel⟩,
   ⟨Region21.cert,Region21.rho,Region21.zRate,Region21.lam4,Region21.lam5,
      Region21.valid,by decide +kernel⟩,
   ⟨Region22.cert,Region22.rho,Region22.zRate,Region22.lam4,Region22.lam5,
      Region22.valid,by decide +kernel⟩,
   ⟨Region23.cert,Region23.rho,Region23.zRate,Region23.lam4,Region23.lam5,
      Region23.valid,by decide +kernel⟩,
   ⟨Region24.cert,Region24.rho,Region24.zRate,Region24.valid,rfl,rfl,by decide +kernel⟩,
   ⟨Region25.cert,Region25.rho,Region25.zRate,Region25.valid,rfl,rfl,by decide +kernel⟩⟩


theorem exclude26_eight (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (he : (Band.heavySet G).card = 8) : False := by
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  exact of_checks G X h4 cap hc (Double.conditions G X h4 cap 26) all_checks_eight he le_rfl
    (Third.included X (fun v => stars_of_three (X v)))
    (colour_book h4 cap X hc (by omega))

#print axioms all_checks_eight
#print axioms exclude26_eight
end Erdos151.Order67.G11.Nine
