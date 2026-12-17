import Order67G11DoubleActual
import Order67G11ElevenAssembly
import Order67G11ElevenRegion1
import Order67G11ElevenRegion2
import Order67G11ElevenRegion3
import Order67G11ElevenRegion4
import Order67G11ElevenRegion5
import Order67G11ElevenRegion6
import Order67G11ElevenRegion7
import Order67G11ElevenRegion8
import Order67G11ElevenRegion9
import Order67G11ElevenRegion10
import Order67G11ElevenRegion11
import Order67G11ElevenRegion12
import Order67G11ElevenRegion13
import Order67G11ElevenRegion14
import Order67G11ElevenRegion15
import Order67G11ElevenRegion16
import Order67G11ElevenRegion17
import Order67G11ElevenRegion18
import Order67G11ElevenRegion19
import Order67G11ElevenRegion20
import Order67G11ElevenRegion21
import Order67G11ElevenRegion22
import Order67G11ElevenRegion23
import Order67G11ElevenRegion24
import Order67G11ElevenRegion25
import Order67G11ElevenRegion26
import Order67G11ElevenRegion27
import Order67G11ElevenRegion28
import Order67G11ElevenRegion29
import Order67G11ElevenRegion30
import Order67G11ElevenRegion31
import Order67G11ElevenRegion32
import Order67G11ElevenRegion33
import Order67G11ElevenRegion34
import Order67G11ElevenRegion35
import Order67G11ElevenRegion36
import Order67G11ElevenRegion37
import Order67G11ElevenRegion38

/-! Eleven heavy vertices. Each interval in the deficit sum is
covered separately for all alternatives. -/
namespace Erdos151.Order67.G11.Eleven
open SimpleGraph Generalisation12.Luna G11Core Frontier.Transfer
open scoped Classical

theorem all_checks (x : Nat) (lo : 8 ≤ x) (hi : x ≤ 11) : Checks x :=
  ⟨⟨Region1.cert,Region1.rho,Region1.zRate,Region1.lam4,Region1.lam5,Region1.lam6,
      Region1.limitRate,Region1.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region2.cert,Region2.rho,Region2.zRate,Region2.lam4,Region2.lam5,Region2.lam6,
      Region2.limitRate,Region2.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region3.cert,Region3.rho,Region3.zRate,Region3.lam4,Region3.lam5,Region3.lam6,
      Region3.limitRate,Region3.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region4.cert,Region4.rho,Region4.zRate,Region4.lam4,Region4.lam5,Region4.lam6,
      Region4.limitRate,Region4.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region5.cert,Region5.rho,Region5.zRate,Region5.lam4,Region5.lam5,Region5.lam6,
      Region5.limitRate,Region5.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region6.cert,Region6.rho,Region6.zRate,Region6.lam4,Region6.lam5,Region6.lam6,
      Region6.limitRate,Region6.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region7.cert,Region7.rho,Region7.zRate,Region7.lam4,Region7.lam5,Region7.lam6,
      Region7.limitRate,Region7.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region8.cert,Region8.rho,Region8.zRate,Region8.lam4,Region8.lam5,Region8.lam6,
      Region8.limitRate,Region8.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region9.cert,Region9.rho,Region9.zRate,Region9.lam4,Region9.lam5,Region9.lam6,
      Region9.limitRate,Region9.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region10.cert,Region10.rho,Region10.zRate,Region10.lam4,Region10.lam5,Region10.lam6,
      Region10.limitRate,Region10.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region11.cert,Region11.rho,Region11.zRate,Region11.lam4,Region11.lam5,Region11.lam6,
      Region11.limitRate,Region11.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region12.cert,Region12.rho,Region12.zRate,Region12.lam4,Region12.lam5,Region12.lam6,
      Region12.limitRate,Region12.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region13.cert,Region13.rho,Region13.zRate,Region13.lam4,Region13.lam5,Region13.lam6,
      Region13.limitRate,Region13.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region14.cert,Region14.rho,Region14.zRate,Region14.lam4,Region14.lam5,Region14.lam6,
      Region14.limitRate,Region14.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region15.cert,Region15.rho,Region15.zRate,Region15.lam4,Region15.lam5,Region15.lam6,
      Region15.limitRate,Region15.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region16.cert,Region16.rho,Region16.zRate,Region16.lam4,Region16.lam5,Region16.lam6,
      Region16.limitRate,Region16.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region17.cert,Region17.rho,Region17.zRate,Region17.lam4,Region17.lam5,Region17.lam6,
      Region17.limitRate,Region17.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region18.cert,Region18.rho,Region18.zRate,Region18.lam4,Region18.lam5,Region18.lam6,
      Region18.limitRate,Region18.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region19.cert,Region19.rho,Region19.zRate,Region19.lam4,Region19.lam5,Region19.lam6,
      Region19.limitRate,Region19.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region20.cert,Region20.rho,Region20.zRate,Region20.lam4,Region20.lam5,Region20.lam6,
      Region20.limitRate,Region20.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region21.cert,Region21.rho,Region21.zRate,Region21.lam4,Region21.lam5,Region21.lam6,
      Region21.limitRate,Region21.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region22.cert,Region22.rho,Region22.zRate,Region22.lam4,Region22.lam5,Region22.lam6,
      Region22.limitRate,Region22.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region23.cert,Region23.rho,Region23.zRate,Region23.lam4,Region23.lam5,Region23.lam6,
      Region23.limitRate,Region23.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region24.cert,Region24.rho,Region24.zRate,Region24.lam4,Region24.lam5,Region24.lam6,
      Region24.limitRate,Region24.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region25.cert,Region25.rho,Region25.zRate,Region25.lam4,Region25.lam5,Region25.lam6,
      Region25.limitRate,Region25.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region26.cert,Region26.rho,Region26.zRate,Region26.lam4,Region26.lam5,Region26.lam6,
      Region26.limitRate,Region26.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region27.cert,Region27.rho,Region27.zRate,Region27.lam4,Region27.lam5,Region27.lam6,
      Region27.limitRate,Region27.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region28.cert,Region28.rho,Region28.zRate,Region28.lam4,Region28.lam5,Region28.lam6,
      Region28.limitRate,Region28.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region29.cert,Region29.rho,Region29.zRate,Region29.lam4,Region29.lam5,Region29.lam6,
      Region29.limitRate,Region29.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region30.cert,Region30.rho,Region30.zRate,Region30.lam4,Region30.lam5,Region30.lam6,
      Region30.limitRate,Region30.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region31.cert,Region31.rho,Region31.zRate,Region31.lam4,Region31.lam5,Region31.lam6,
      Region31.limitRate,Region31.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region32.cert,Region32.rho,Region32.zRate,Region32.lam4,Region32.lam5,Region32.lam6,
      Region32.limitRate,Region32.valid,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region33.cert,Region33.rho,Region33.zRate,Region33.lam4,Region33.lam5,Region33.lam6,
      Region33.valid,rfl,rfl,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region34.cert,Region34.rho,Region34.zRate,Region34.lam4,Region34.lam5,Region34.lam6,
      Region34.valid,rfl,rfl,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region35.cert,Region35.rho,Region35.zRate,Region35.lam4,Region35.lam5,Region35.lam6,
      Region35.valid,rfl,rfl,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region36.cert,Region36.rho,Region36.zRate,Region36.lam4,Region36.lam5,Region36.lam6,
      Region36.valid,rfl,rfl,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region37.cert,Region37.rho,Region37.zRate,Region37.lam4,Region37.lam5,Region37.lam6,
      Region37.valid,rfl,rfl,(by interval_cases x <;> decide +kernel)⟩,
   ⟨Region38.cert,Region38.rho,Region38.zRate,Region38.lam4,Region38.lam5,Region38.lam6,
      Region38.valid,rfl,rfl,(by interval_cases x <;> decide +kernel)⟩⟩

theorem exclude26 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (he : (Band.heavySet G).card = 11) : False := by
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  exact of_checks G X h4 cap hc (Double.conditions G X h4 cap 26) (all_checks 11 (by decide) (by decide)) he le_rfl
    (Third.included X (fun v => stars_of_three (X v)))
    (colour_split h4 cap X hc (by omega))

#print axioms all_checks
#print axioms exclude26
end Erdos151.Order67.G11.Eleven
