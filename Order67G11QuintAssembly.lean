import Order67G11QuintScan
import Order67G11QuintColourScan
import Order67G11QuintSmall
import Order67G11ExtendedFits
import Order67G11ExtendedClip
import Order67G11ExtendedRaw
import Order67G11TenRootGlobal
import Order67G11TenRootBoost

/-! Use 192 raw units at degree thirteen with at least nine bare
neighbours. The lower bound on the low-vertex sum selects one of
three sets of prices for a pure vertex of degree ten. -/
namespace Erdos151.Order67.G11.Quint
open Finset SimpleGraph G12 Generalisation12.Luna Extended
open TwentyFive (reqM0 reqN0 reqL0 reqE0)
open scoped Classical

structure Checks : Prop where
  smallA : Fits 5 0 (terms 0 true true true) reqSmall5
  mediumA : Fits 5 0 (terms 0 false true false) reqM0
  nextA : Fits 5 0 (terms 0 false true true) reqN0
  last : Fits 5 0 (terms 0 false false false) reqL0
  energy : Fits 5 0 (terms 0 false false false) reqE0
  colour : ColourFits 5 (terms 0 false false false)
  smallB : Fits 5 24 (terms 0 true true false) reqSmall5
  smallC : Fits 5 29 (terms 0 true false false) reqSmall5
  nextB : Fits 5 24 (terms 0 false false false) reqN0
  mediumB : Fits 5 29 (terms 0 false false false) reqM0

theorem of_checks (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (he : (Band.heavySet G).card = 5)
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m) (P : Checks) : False := by
  have base := raw_funds G X h4 cap C
    (clip_available G h4 cap (strong10:=false) (extra10:=false) (by simp) (by simp))
  have three : Covered G X m 5 reqSmall5 (fun _ => levy) ∧
      Covered G X m 5 reqM0 (fun _ _ => 0) ∧ Covered G X m 5 reqN0 (fun _ _ => 0) := by
    rcases PureAnchor.Ten.clip_or_short G h4 cap hc with high|strong
    · have z : 29 ≤ zTotal G := by rw [zTotal_eq]; exact high
      exact ⟨P.smallC.use base z,P.mediumB.use base z,P.nextB.use base (by omega)⟩
    have mid := raw_funds G X h4 cap C
      (clip_available G h4 cap (strong10:=true) (extra10:=false) (fun _ => strong) (by simp))
    rcases PureAnchor.Ten.boost 4 (by decide) G h4 cap hc with low|extra
    · have z : 24 ≤ zTotal G := by rw [zTotal_eq]; exact low
      exact ⟨P.smallB.use mid z,P.mediumA.use mid (Nat.zero_le _),P.nextB.use base z⟩
    have full := raw_funds G X h4 cap C
      (clip_available G h4 cap (strong10:=true) (extra10:=true) (fun _ => strong) (fun _ => extra))
    exact ⟨P.smallA.use full (Nat.zero_le _),P.mediumA.use mid (Nat.zero_le _),
      P.nextA.use full (Nat.zero_le _)⟩
  refine exclude_of_coverage G X m 5 h4 cap hc he (by decide) reqSmall5 (fun _ => levy)
    (small G X h4 cap hc he) (P.colour.use base) three.1 ?_
  intro r hr
  simp only [large,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact three.2.1
  · exact three.2.2
  · exact P.last.use base (Nat.zero_le _)
  · exact P.energy.use base (Nat.zero_le _)

#print axioms of_checks
end Erdos151.Order67.G11.Quint
