import order67_lean.master.AcrossCut
import order67_lean.master.AcrossRows
import order67_lean.master.Exclude30
import order67_lean.master.Prices31E18
import order67_lean.master.Prices31E26
import order67_lean.master.Prices31E34

/-! For small excess charge active contacts with every inactive low.
From 26 onward, the strengthened deletion recurrence suffices. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {r : V → Nat} {c : Book} {a : AcrossRates}

theorem across_price (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (H : highCount G = c.H) (L : Links G r) (h : Inputs L) (b : AcrossChecked c a)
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
    exact b.vertex _ group _ variant (legal_occurs k stop p v) _ _ hr ha h8
  · have x : Exterior41.total (atBare c G) ≤ 435 * (c.f.bare : Int) :=
      bare_bound (c := loose c) k cap p b.checks
    have y : Exterior41.total (atMark c G) ≤ 435 * (c.f.mark : Int) :=
      mark_bound (c := loose c) k cap p b.checks
    exact Int.add_le_add (Int.add_le_add x y) cost

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000
theorem first31 : acrossGrid p31_e18 p31_e18Root 7044032604528 18 4 = true := by decide +kernel
theorem mid31 : priceGrid p31_e26 26 4 = true := by decide +kernel
theorem end31 : priceGrid p31_e34 34 28 = true := by decide +kernel


theorem exclude31 (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (done : Complete G)
    (bad : ¬ Colourable (marked G)) (eq : highCount G = 31)
    (tables : ShortTables) (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (size : 27 ≤ supportSize G) (lo : 18 ≤ exc (J G)) (hi : exc (J G) ≤ 88)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (L : Links G r) (h : Inputs L) (ret : ∀ v, Retains G v (r v)) : False := by
  have := support_bound k cap
  have top : supportSize G ≤ 37 := by omega
  have paid := force_payment k cap stop bad top fl ex hi nine ten ret
  have fees := Selection32.validReduced12 nine ten
  have d := internal_le_debt k cap
  have debtHi := debt_upper G
  have even := internal_even G
  by_cases first : exc (J G) ≤ 24
  · have cost := across_bound (c := p31_e18) k cap tables fl ex (by omega) L fees eq p31_e18Root
      (show 67 ≤ 9 + 31 + supportSize G by omega) ⟨first,by decide +kernel⟩
    have cut := acrossGrid_sound first31 size (show supportSize G + 31 ≤ 67 by omega)
      lo (by omega) (by omega) d (by omega)
    exact exclude (across_price k cap stop eq L h p31_e18_checked p31_e18_private cost cut)
      (by rw [p31_e18_upper]; decide) paid
  by_cases mid : exc (J G) ≤ 32
  · have cost := root_nonneg (c := p31_e26) k cap done tables fl ex (by omega) L fees eq
      p31_e26Root (.inl ⟨rfl,rfl⟩)
    have cut := priceGrid_sound mid31 size (by omega) (by omega) (by omega) d (by omega)
    exact exclude (middle_price k cap stop eq L h p31_e26_checked cost p31_e26_private cut)
      (by rw [p31_e26_upper]; decide) paid
  have cost := root_nonneg (c := p31_e34) k cap done tables fl ex (by omega) L fees eq
    p31_e34Root (.inl ⟨rfl,rfl⟩)
  have cut := priceGrid_sound end31 size (by omega) (by omega) (by omega) d (by omega)
  exact exclude (middle_price k cap stop eq L h p31_e34_checked cost p31_e34_private cut)
    (by rw [p31_e34_upper]; decide) paid

end Erdos151.Order67.Master
