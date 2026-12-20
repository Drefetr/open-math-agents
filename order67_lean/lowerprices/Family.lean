import order67_lean.lowerprices.Eight
import order67_lean.lowerprices.P27_excess
import order67_lean.lowerprices.P28_excess
import order67_lean.lowerprices.P29_excess
import order67_lean.lowerprices.P27_e8

namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41 Lower33
variable {G : Host} {k : V → Nat}

theorem excess27 (h4 : K4Free G) (cap : Cap G) (H : highCount G = 27)
    (L : Links G k) (h : Inputs L) : full G ≤ 94 ∧ exc (J G) ≤ 94 := by
  have cert := full_bound h4 cap H L h P27_excess.columns P27_excess.privOK
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  rw [P27_excess.result] at cert
  unfold scale at cert
  have := crossing_identity h4
  have := internal_even G
  have := crossing_nonneg G
  omega

theorem excess28 (h4 : K4Free G) (cap : Cap G) (H : highCount G = 28)
    (L : Links G k) (h : Inputs L) : full G ≤ 96 ∧ exc (J G) ≤ 96 := by
  have cert := full_bound h4 cap H L h P28_excess.columns P28_excess.privOK
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  rw [P28_excess.result] at cert
  unfold scale at cert
  have := crossing_identity h4
  have := internal_even G
  have := crossing_nonneg G
  omega

theorem excess29 (h4 : K4Free G) (cap : Cap G) (H : highCount G = 29)
    (L : Links G k) (h : Inputs L) : full G ≤ 97 ∧ exc (J G) ≤ 96 := by
  have cert := full_bound h4 cap H L h P29_excess.columns P29_excess.privOK
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  rw [P29_excess.result] at cert
  unfold scale at cert
  have := crossing_identity h4
  have := internal_even G
  have := crossing_nonneg G
  omega

theorem exclude27_e8 (h4 : K4Free G) (cap : Cap G) (H : highCount G = 27)
    (bad : ¬ Colourable (marked G)) (L : Links G k) (h : Inputs L)
    (floor : WitnessCore.OrderFloor G 21) (den : WeakDensity G)
    (fl : Weighted66 G) (pair : Pair66 G k) (small : exc (J G) ≤ 14) : False := by
  obtain ⟨x,hx,good,_,z⟩ := e8_cut h4 cap (by omega) bad floor den small
  have row := one_row h4 cap fl pair small hx good
  have cut : CutRow P27_e8.book G (oneLoss G x) := by
    change scale * (39 * oneLoss G x + 3 * bonus (exc (J G))) -
      (479962458 * (supportSize G : Int) + 6543816350 * exc (J G) +
       917647059 * debt G) + (-1329081120) ≤ 0
    omega
  exact no_slice h4 cap H L h P27_e8.columns P27_e8.privOK rfl
    (by rw [P27_e8.result]; decide) cut row

/-- Common entry for the first four high counts, before invoking any deletion result. -/
theorem early (h4 : K4Free G) (cap : Cap G) (lo : 26 ≤ highCount G)
    (hi : highCount G ≤ 29) (L : Links G k) (h : Inputs L) :
    full G ≤ 97 ∧ exc (J G) ≤ 96 := by
  have choices : highCount G = 26 ∨ highCount G = 27 ∨ highCount G = 28 ∨
      highCount G = 29 := by omega
  rcases choices with a|a|a|a
  · have := excess26 h4 cap a L h
    omega
  · have := excess27 h4 cap a L h
    omega
  · have := excess28 h4 cap a L h
    omega
  · exact excess29 h4 cap a L h

theorem early_entry (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (lo : 26 ≤ highCount G) (hi : highCount G ≤ 29)
    (floor : WitnessCore.OrderFloor G 21) (den : WeakDensity G)
    (contacts : ∀ k (L : Links G k), (∀ x, Retains G x (k x)) →
      (∀ x, ∃ I, count I = k x ∧ Saturated (L.F x) ((marked G).adj x) I) → Contacts L) :
    21 ≤ supportSize G ∧ supportSize G + highCount G ≤ 67 ∧
    8 ≤ exc (J G) ∧ exc (J G) ≤ 96 ∧ exc (J G) % 2 = 0 ∧
    14 * (supportSize G : Int) ≤ 48 * exc (J G) ∧
    exc (J G) ≤ debt G ∧ debt G ≤ 5 * (supportSize G : Int) ∧
    full G = exc (J G) + crossing G ∧ full G ≤ 97 := by
  obtain ⟨k,L,ret,sat⟩ := completedLinks h4
  obtain ⟨f,e⟩ := early h4 cap lo hi L ((contacts k L ret sat).inputs h4 cap ret)
  obtain ⟨size,lb,density⟩ := initial_density h4 cap lo bad floor den
  have top := support_bound h4 cap
  exact ⟨size,by omega,lb,e,internal_even G,density,internal_le_debt h4 cap,debt_upper G,
    crossing_identity h4,f⟩

end Erdos151.Order67.LowerPrices
