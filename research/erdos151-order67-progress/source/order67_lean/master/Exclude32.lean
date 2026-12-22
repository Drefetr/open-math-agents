import order67_lean.master.Debt32
import order67_lean.master.Prices32CleanE18

/-! At small excess the seven-cut signing removes every exterior mark.
The surviving vertex columns have a second strict price. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {r : V → Nat} {c : Book} {a : AcrossRates}

theorem clean_price (few : crossing G ≤ 7) (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (H : highCount G = c.H) (L : Links G r) (h : Inputs L) (b : CleanChecked c a)
    (ok : PrivOK c) {loss : Int}
    (cost : acrossCost a c.H (supportSize G) (exc (J G)) ≤ Exterior41.total (fun v =>
      acrossBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)))
    (cut : scale * (3 * loss) - livePrice c G + c.one -
      acrossCost a c.H (supportSize G) (exc (J G)) ≤ c.f.cut) :
    scale * (wScore G r loss - 87 * 1336) ≤ weightedUpper c := by
  let bonus := fun v =>
    acrossBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)
  have p := profile_of_contacts k cap L h.floors h.retention h.eleven h.twelve h.five
  refine weighted_lift (c := c) (n := 10^16) (m := c.f.bare) (l := c.f.mark)
    k cap H L h b.checks bonus ?_ ?_ ok cut
  · intro v
    obtain ⟨group,variant⟩ := listed k cap p v
    obtain ⟨hr,ha,h8⟩ := across_domain k cap v
    refine b.vertex _ group _ variant (legal_occurs k stop p v) _ _ hr ha h8 ?_
    intro off
    exact seven_degree k stop few v (fun hv => Bool.noConfusion
      (((key_active G v).mpr hv).symm.trans off))
  · have x : Exterior41.total (atBare c G) ≤ 435 * (c.f.bare : Int) :=
      bare_bound (c := loose c) k cap p b.checks
    have y : Exterior41.total (atMark c G) ≤ 435 * (c.f.mark : Int) :=
      mark_bound (c := loose c) k cap p b.checks
    exact Int.add_le_add (Int.add_le_add x y) cost

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000
theorem clean32_test : acrossGrid p32_clean p32_cleanRoot 0 18 2 loss32 = true :=
  by decide +kernel

theorem exclude32 (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (done : Complete G)
    (bad : ¬ Colourable (marked G)) (eq : highCount G = 32)
    (tables : ShortTables) (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (size : 27 ≤ supportSize G) (lo : 18 ≤ exc (J G)) (hi : exc (J G) ≤ 88)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (L : Links G r) (h : Inputs L) (ret : ∀ v, Retains G v (r v)) : False := by
  have top := upper32 k cap stop done bad eq tables fl ex size hi nine ten L h ret
  have bound := debt32 k cap stop bad eq tables fl ex size lo top nine ten L h ret
  have := crossing_identity k
  have := full_le_debt k cap
  have few : crossing G ≤ 7 := by omega
  have := support_bound k cap
  have paid := force32_payment k cap stop bad (by omega) fl ex hi nine ten ret
  have even := internal_even G
  have cost := across_bound (c := p32_clean) k cap tables fl ex (by omega) L
    (Selection32.validReduced12 nine ten) eq p32_cleanRoot
    (show 67 ≤ 8 + 32 + supportSize G by omega) ⟨top,by decide +kernel⟩
  have cut := acrossGrid_sound clean32_test size (show supportSize G + 32 ≤ 67 by omega)
    lo (by omega) (by omega) (internal_le_debt k cap) (by omega)
  exact exclude (clean_price few k cap stop eq L h p32_clean_checked p32_clean_private cost cut)
    (by rw [p32_clean_upper]; decide) paid

end Erdos151.Order67.Master
