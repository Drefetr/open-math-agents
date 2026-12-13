import Order67ThirteenHighTwelveTwoMarkSuppliedGraphBridge
import Order67ThirteenHighTwelveSuppliedProfileOriginal

/-! Original four-hypothesis exclusion of supplied profiles 110 through 115. -/
namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open ElevenHighThirteen (spokes)
open scoped Classical
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def TwoHubFacts (p : Profile) : Prop :=
  p.rows = suppliedTwoHubRows ∧ p.marks = 2 ∧ p.b 0 = 8 ∧ p.b 1 = 8 ∧ p.b 11 = 10 ∧ p.b 12 = 10

private instance (p : Profile) : Decidable (TwoHubFacts p) := by unfold TwoHubFacts; infer_instance

private theorem supplied_two_hub_facts : ∀ k : Fin 134, 110 ≤ k.val → k.val ≤ 115 →
    TwoHubFacts (suppliedProfiles[k.val]?.getD default) := by decide +kernel

theorem original_supplied_profiles_110_to_115_impossible
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum = 12)
    (k : Fin 134) (hlo : 110 ≤ k.val) (hhi : k.val ≤ 115) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    Realizes G H (suppliedProfiles[k.val]?.getD default) → False := by
  intro H hReal
  let p := suppliedProfiles[k.val]?.getD default
  have hFacts : TwoHubFacts p := supplied_two_hub_facts k hlo hhi
  obtain ⟨hRows,hMarks,hB0,hB1,hB11,hB12⟩ := hFacts
  change Realizes G H p at hReal
  obtain ⟨hCount,e,hImg,hBits,_,hFix⟩ := hReal
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,
    fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hBits' (i j : Fin 13) : (row suppliedTwoHubRows i).testBit j = true ↔ Bare G (e i) (e j) := by
    rw [← hRows]
    exact hBits i j
  have hCount' : (H.filter fun z => spokes G H z = 8).card = 2 := by omega
  have h0 : bareDegree G (e 0) = 8 := by
    have hh := hFix 0 (by omega)
    omega
  have h1 : bareDegree G (e 1) = 8 := by
    have hh := hFix 1 (by omega)
    omega
  have h11 : bareDegree G (e 11) = 10 := by
    have hh := hFix 11 (by omega)
    omega
  have h12 : bareDegree G (e 12) = 10 := by
    have hh := hFix 12 (by omega)
    omega
  exact two_hub_labelled_original_impossible ctx hH ha e hImg hBits' hCount' h0 h1 h11 h12

#print axioms original_supplied_profiles_110_to_115_impossible
end Erdos151.Order67.RankTwelveProfile
