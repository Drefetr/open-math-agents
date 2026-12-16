import Order67G11QuadScan
import Order67G11QuadColourScan
import Order67G11QuadSmall
import Order67G11ExtendedFits
import Order67G11ExtendedClip
import Order67G11TenRootGlobal

/-! One comparison uses the clipped improvement at ten. The other
prices the shortfall of the low vertices. The two branches share the
certificates for the colourable case and three large cases. -/
namespace Erdos151.Order67.G11.Quad
open Finset SimpleGraph G12 Generalisation12.Luna Extended
open TwentyFive (reqM0 reqN0 reqL0 reqE0)
open scoped Classical

structure Checks : Prop where
  smallA : Fits 4 0 (terms 0 true true) reqSmall4
  medium : Fits 4 0 (terms 0 false false) reqM0
  nextA : Fits 4 0 (terms 0 false true) reqN0
  last : Fits 4 0 (terms 0 false false) reqL0
  energy : Fits 4 0 (terms 0 false false) reqE0
  colour : ColourFits 4 (terms 0 false false)
  smallB : Fits 4 29 (terms 0 true false) reqSmall4
  nextB : Fits 4 29 (terms 0 false false) reqN0

theorem of_checks (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (he : (Band.heavySet G).card = 4)
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m) (P : Checks) : False := by
  have base := Triple.funds G X h4 cap C
    (clip_available G h4 cap (strong10:=false) (extra10:=false) (by simp) (by simp))
  have both : Covered G X m 4 reqSmall4 (fun _ => levy) ∧
      Covered G X m 4 reqN0 (fun _ _ => 0) := by
    rcases PureAnchor.Ten.clip_or_short G h4 cap hc with short|clipped
    · have z : 29 ≤ zTotal G := by rw [zTotal_eq]; exact short
      exact ⟨P.smallB.use base z,P.nextB.use base z⟩
    have full := Triple.funds G X h4 cap C
      (clip_available G h4 cap (strong10:=true) (extra10:=false) (fun _ => clipped) (by simp))
    exact ⟨P.smallA.use full (Nat.zero_le _),P.nextA.use full (Nat.zero_le _)⟩
  refine exclude_of_coverage G X m 4 h4 cap hc he (by decide) reqSmall4 (fun _ => levy)
    (small G X h4 cap hc he) (P.colour.use base) both.1 ?_
  intro r hr
  simp only [large,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact P.medium.use base (Nat.zero_le _)
  · exact both.2
  · exact P.last.use base (Nat.zero_le _)
  · exact P.energy.use base (Nat.zero_le _)

#print axioms of_checks
end Erdos151.Order67.G11.Quad
