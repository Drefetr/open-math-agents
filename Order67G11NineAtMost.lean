import Order67G11NineExact

/-! Reuse the nine-heavy certificates at every heavy population at most nine. -/
namespace Erdos151.Order67.G11.Nine
open SimpleGraph Generalisation12.Luna G11Core Frontier.Transfer
open scoped Classical

theorem all_checks_of_le_nine (x : Nat) (hx : x ≤ 9) : Checks x :=

  ⟨⟨Region1.cert,Region1.rho,Region1.zRate,Region1.lam4,Region1.lam5,
      Region1.valid,Region1.negative_le x hx⟩,
   ⟨Region2.cert,Region2.rho,Region2.zRate,Region2.lam4,Region2.lam5,
      Region2.valid,Region2.negative_le x hx⟩,
   ⟨Region3.cert,Region3.rho,Region3.zRate,Region3.lam4,Region3.lam5,
      Region3.valid,Region3.negative_le x hx⟩,
   ⟨Region4.cert,Region4.rho,Region4.zRate,Region4.lam4,Region4.lam5,
      Region4.valid,Region4.negative_le x hx⟩,
   ⟨Region5.cert,Region5.rho,Region5.zRate,Region5.lam4,Region5.lam5,
      Region5.valid,Region5.negative_le x hx⟩,
   ⟨Region6.cert,Region6.rho,Region6.zRate,Region6.lam4,Region6.lam5,
      Region6.valid,Region6.negative_le x hx⟩,
   ⟨Region7.cert,Region7.rho,Region7.zRate,Region7.valid,rfl,rfl,Region7.negative_le x hx⟩,
   ⟨Region8.cert,Region8.rho,Region8.zRate,Region8.lam4,Region8.lam5,
      Region8.valid,Region8.negative_le x hx⟩,
   ⟨Region9.cert,Region9.rho,Region9.zRate,Region9.lam4,Region9.lam5,
      Region9.valid,Region9.negative_le x hx⟩,
   ⟨Region10.cert,Region10.rho,Region10.zRate,Region10.lam4,Region10.lam5,
      Region10.valid,Region10.negative_le x hx⟩,
   ⟨Region11.cert,Region11.rho,Region11.zRate,Region11.lam4,Region11.lam5,
      Region11.valid,Region11.negative_le x hx⟩,
   ⟨Region12.cert,Region12.rho,Region12.zRate,Region12.lam4,Region12.lam5,
      Region12.valid,Region12.negative_le x hx⟩,
   ⟨Region13.cert,Region13.rho,Region13.zRate,Region13.lam4,Region13.lam5,
      Region13.valid,Region13.negative_le x hx⟩,
   ⟨Region14.cert,Region14.rho,Region14.zRate,Region14.lam4,Region14.lam5,
      Region14.valid,Region14.negative_le x hx⟩,
   ⟨Region15.cert,Region15.rho,Region15.zRate,Region15.lam4,Region15.lam5,
      Region15.valid,Region15.negative_le x hx⟩,
   ⟨Region16.cert,Region16.rho,Region16.zRate,Region16.lam4,Region16.lam5,
      Region16.valid,Region16.negative_le x hx⟩,
   ⟨Region17.cert,Region17.rho,Region17.zRate,Region17.lam4,Region17.lam5,
      Region17.valid,Region17.negative_le x hx⟩,
   ⟨Region18.cert,Region18.rho,Region18.zRate,Region18.lam4,Region18.lam5,
      Region18.valid,Region18.negative_le x hx⟩,
   ⟨Region19.cert,Region19.rho,Region19.zRate,Region19.lam4,Region19.lam5,
      Region19.valid,Region19.negative_le x hx⟩,
   ⟨Region20.cert,Region20.rho,Region20.zRate,Region20.lam4,Region20.lam5,
      Region20.valid,Region20.negative_le x hx⟩,
   ⟨Region21.cert,Region21.rho,Region21.zRate,Region21.lam4,Region21.lam5,
      Region21.valid,Region21.negative_le x hx⟩,
   ⟨Region22.cert,Region22.rho,Region22.zRate,Region22.lam4,Region22.lam5,
      Region22.valid,Region22.negative_le x hx⟩,
   ⟨Region23.cert,Region23.rho,Region23.zRate,Region23.lam4,Region23.lam5,
      Region23.valid,Region23.negative_le x hx⟩,
   ⟨Region24.cert,Region24.rho,Region24.zRate,Region24.valid,rfl,rfl,Region24.negative_le x hx⟩,
   ⟨Region25.cert,Region25.rho,Region25.zRate,Region25.valid,rfl,rfl,Region25.negative_le x hx⟩⟩


theorem exclude26_le_nine (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) {x : Nat}
    (he : (Band.heavySet G).card = x) (hx : x ≤ 9) : False := by
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  exact of_checks G X h4 cap hc (Double.conditions G X h4 cap 26) (all_checks_of_le_nine x hx) he hx
    (Third.included X (fun v => stars_of_three (X v)))
    (colour_book h4 cap X hc (by omega))

theorem exclude26 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (he : (Band.heavySet G).card = 9) : False :=
  exclude26_le_nine G h4 cap hc (x := 9) he le_rfl

#print axioms all_checks_of_le_nine
#print axioms exclude26_le_nine
#print axioms exclude26
end Erdos151.Order67.G11.Nine
