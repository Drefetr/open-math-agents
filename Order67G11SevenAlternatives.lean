import Order67G11SevenClip
import Order67G11SevenCoverage
import Order67G11ExtendedRaw
import Order67G11TenRootBoost
import Order67G11TenRootGlobal

/-! The comparisons use four ranges for the sum Z of low-vertex
deficits. The cut points are 24, 29 and 35. -/
namespace Erdos151.Order67.G11.Seven
open Finset SimpleGraph G12 G11Core Generalisation12.Luna
open TwentyFive (reqM0 reqN0 reqL0 reqE0)
open Extended (Covered zTotal zTotal_eq raw_funds)
open scoped Classical

structure Checks (x : Nat) : Prop where
  smallA : Fits x 0 true 6 5 reqSmall7
  mediumA : Fits x 0 false 6 5 reqM0
  nextA : Fits x 0 false 6 5 reqN0
  lastA : Fits x 0 false 6 0 reqL0
  energy : Fits x 0 false 0 0 reqE0
  colour : ColourFits x
  smallB : Fits x 24 true 6 0 reqSmall7
  smallC : Fits x 29 true 0 0 reqSmall7
  mediumB : Fits x 24 false 6 0 reqM0
  mediumC : Fits x 29 false 4 0 reqM0
  mediumD : Fits x 35 false 0 0 reqM0
  nextB : Fits x 24 false 6 0 reqN0
  nextC : Fits x 29 false 0 0 reqN0
  lastB : Fits x 29 false 0 0 reqL0

structure Cleared (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (m : Fin 67 → Nat) (x : Nat) : Prop where
  small : Covered G X m x reqSmall7 levy
  medium : Covered G X m x (unrestricted reqM0) (fun _ _ => 0)
  next : Covered G X m x (unrestricted reqN0) (fun _ _ => 0)
  last : Covered G X m x (unrestricted reqL0) (fun _ _ => 0)

theorem alternatives (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m) {x : Nat} (P : Checks x)
    (base : Triple.Funds G X m Extended.rawPlus (clip 0 0)) : Cleared G X m x := by
  rcases PureAnchor.Ten.clip_or_short G h4 cap hc with late|strong
  · have z : 29 ≤ zTotal G := by rw [zTotal_eq]; exact late
    refine ⟨P.smallC.use base z,?_,P.nextC.use base z,P.lastB.use base z⟩
    rcases PureAnchor.Ten.menu 4 126 35 (Or.inl ⟨rfl,rfl,rfl⟩) G h4 cap hc with big|weak
    · exact P.mediumD.use base (by rw [zTotal_eq]; exact big)
    have F := raw_funds G X h4 cap C
      (clipped G h4 cap (a:=4) (c:=0) (fun _ => weak) (by simp))
    exact P.mediumC.use F z
  have mid := raw_funds G X h4 cap C
    (clipped G h4 cap (a:=6) (c:=0) (fun _ => strong) (by simp))
  have finish := P.lastA.use mid (Nat.zero_le _)
  rcases PureAnchor.Ten.boost_five G h4 cap hc with many|extra
  · have z : 24 ≤ zTotal G := by rw [zTotal_eq]; exact many
    exact ⟨P.smallB.use mid z,P.mediumB.use mid z,P.nextB.use mid z,finish⟩
  have full := raw_funds G X h4 cap C
    (clipped G h4 cap (a:=6) (c:=5) (fun _ => strong) (fun _ => extra))
  exact ⟨P.smallA.use full (Nat.zero_le _),P.mediumA.use full (Nat.zero_le _),
    P.nextA.use full (Nat.zero_le _),finish⟩

#print axioms alternatives
end Erdos151.Order67.G11.Seven
