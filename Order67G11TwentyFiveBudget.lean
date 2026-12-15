import Order67G11PureCheck
import Order67G11TwentyFiveFloor

/-! Parameters shared by each local check and its graph proof. The width
bounds degree plus bare degree at each vertex.
Full prices use the stronger contact bounds at bare degrees eleven
and twelve. The other mode disables the price for their extra terms. -/
namespace Erdos151.Order67.G11.TwentyFive

structure Budget where
  highs : Nat
  width : Nat
  full : Bool

def standard : Budget := ⟨25,26,true⟩

def Budget.raw (K : Budget) (d b t : Nat) : Nat :=
  if K.full then floor d b t
  else if d = 10 ∧ b = 10 then (if K.width ≤ 21 then 124 else 120)
  else G12.strongContactFloorAt 67 13 d b

def Budget.clip (K : Budget) (d b t : Nat) : Nat :=
  if K.full then clipped d b t
  else if d = 10 ∧ b = 10 then (if K.width ≤ 21 ∨ t ≤ 6 then 124 else 122)
  else G12.strongContactFloorAt 67 13 d b

theorem Budget.low_eq (K : Budget) {d b t : Nat} (lo : b < 6) :
    K.clip d b t = K.raw d b t := by
  unfold Budget.clip Budget.raw
  split
  · exact TwentyFive.low_eq lo
  rw [if_neg (by omega),if_neg (by omega)]

def Budget.priceGuard (K : Budget) (L : Band.System) : Nat :=
  L.nu + (if K.full then 0 else L.mu)

theorem Budget.noNu (K : Budget) {L : Band.System} (h : K.priceGuard L = 0) :
    L.nu = 0 := by
  unfold priceGuard at h
  omega

theorem Budget.full_of_price (K : Budget) {L : Band.System} (h : K.priceGuard L = 0)
    (p : L.mu ≠ 0) : K.full = true := by
  unfold priceGuard at h
  split at h
  · assumption
  omega

end Erdos151.Order67.G11.TwentyFive
