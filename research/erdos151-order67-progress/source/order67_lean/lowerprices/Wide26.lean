import order67_lean.lowerprices.Excess
import order67_lean.lowerprices.LossTable
import order67_lean.lowerprices.P26_e30

/-! At H=26 one unweighted price suffices after the full price. We enlarge
only the cut defect. No weighted comparison or e8 theorem is required. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41 Lower33
variable {G : Host} {k : V → Nat}

noncomputable def loss26 (G : Host) : Int :=
  let t := supportSize G
  let e := (exc (J G)).toNat
  Loss.get (Loss.lookup t e) e (debt G).toNat

/-- Exact arithmetic on every emitted even row of the T56 table. -/
theorem loss_bound {t e d : Nat} (lb : 21 ≤ t) (ub : t ≤ 41) (lo : 8 ≤ e)
    (hi : e ≤ 102) (even : e % 2 = 0) (den : 14*t ≤ 48*e) (paid : e ≤ d)
    (top : d ≤ 5*t) :
    7 * Loss.get (Loss.lookup t e) e d + 107 ≤ 3*t + 9*e + 7*d :=
  Loss.line_sound (Loss.checked lb ub) lo hi even den paid top

def wide : Book :=
  { P26_e30.book with f := {P26_e30.book.f with cut := 43457142903} }

theorem wide_checked : Checked wide := by
  exact ⟨P26_e30.columns.single,P26_e30.columns.pair⟩

theorem wide_upper : wide.upper = -14835296432 := by decide +kernel

theorem wide_cut (h4 : K4Free G) (cap : Cap G) (hh : 26 ≤ highCount G)
    (bad : ¬ Colourable (marked G)) (floor : WitnessCore.OrderFloor G 21)
    (den : WeakDensity G) (top : full G < 103) : CutRow wide G (loss26 G) := by
  obtain ⟨size,_,slope⟩ := initial_density h4 cap hh bad floor den
  obtain ⟨t,lo,hi,even,pay,maxD,_⟩ := initial h4 cap hh size slope top
  have a := loss_bound (e := (exc (J G)).toNat) (d := (debt G).toNat)
    size t (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  change scale * (39 * loss26 G + 0) -
    (1671428571 * (supportSize G : Int) + 5014285714 * exc (J G) +
      3900000000 * debt G) + 103071428571 ≤ 43457142903
  simp only [scale, loss26]
  omega

/-- Entry conditions are conclusions of the price and witness hypotheses.
The remaining comparison is the ordinary (unweighted) initial loss. -/
def Live26 (G : Host) (k : V → Nat) : Prop :=
  21 ≤ supportSize G → supportSize G ≤ 41 → 8 ≤ exc (J G) →
    exc (J G) ≤ 102 → exc (J G) % 2 = 0 →
    14 * (supportSize G : Int) ≤ 48 * exc (J G) →
    exc (J G) ≤ debt G → debt G ≤ 5 * (supportSize G : Int) →
    DeletionRow G k false (loss26 G)

theorem exclude26 (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (H : highCount G = 26) (L : Links G k) (h : Inputs L)
    (floor : WitnessCore.OrderFloor G 21) (den : WeakDensity G)
    (live : Live26 G k) : False := by
  have top := (excess26 h4 cap H L h).2.2
  obtain ⟨size,_,slope⟩ := initial_density h4 cap (by omega) bad floor den
  obtain ⟨t,lo,hi,even,pay,maxD,_⟩ := initial h4 cap (by omega) size slope top
  have cut := wide_cut h4 cap (by omega) bad floor den top
  exact no_slice h4 cap H L h wide_checked P26_e30.privOK rfl
    (by rw [wide_upper]; decide) cut (live size t lo hi even slope pay maxD)

/-- A consumer entirely on the original host. Saturation is local to each link. -/
theorem exclude_original26 (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (H : highCount G = 26) (floor : WitnessCore.OrderFloor G 21) (den : WeakDensity G)
    (rows : ∀ k (L : Links G k), (∀ x, Retains G x (k x)) →
      (∀ x, ∃ I, count I = k x ∧ Saturated (L.F x) ((marked G).adj x) I) →
        Contacts L ∧ Live26 G k) : False := by
  obtain ⟨k,L,ret,sat⟩ := completedLinks h4
  obtain ⟨contacts,live⟩ := rows k L ret sat
  exact exclude26 h4 cap bad H L (contacts.inputs h4 cap ret) floor den live

end Erdos151.Order67.LowerPrices
