import Order67ThirteenHighPrivatePoolCutoff
import Order67ThirteenHighElevenRootedNineSevenProjectionLuna
import Order67ThirteenHighTwelveMixedNineSevenCuts
import Order67ThirteenHighTwelveMissedPool

/-! We keep the actual labelled rank-eleven probe and the common-pool restrictions at rank twelve. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankTwelveSupport
open scoped Classical

def RankElevenNineSevenProjection (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (p : Fin 67) : Prop :=
    ∃ (e : Endpoint G H (bareRow G p)) (o : Fin 7 ↪ Fin 67)
      (B : SimpleGraph (Fin 7)) (m : Fin 6 → ℕ) (f : Fin 13 ↪ Fin 67),
      e.J.card = 11 ∧ e.width = 6 ∧ e.floor + 47 = 11 * e.J.card ∧
      p ∉ e.J ∧ bareContacts G e.J p = 7 ∧
      (e.J ∩ H).card = 6 ∧ (∀ y ∈ e.J ∩ H, bareDegree G y = 9) ∧
      (bareRow G p ∩ H) ⊆ e.J ∧
      5 ≤ bareContacts G (e.J \ H) p ∧
      (∀ z ∈ H \ e.J, z ≠ p → bareContacts G (e.J ∩ H) z ≤ 2) ∧
      univ.map o = H \ e.J ∧
      (∀ i j, B.Adj i j ↔ Bare G (o i) (o j)) ∧
      Monotone m ∧ (∀ j, m j < 2^7) ∧ univ.map f = H ∧
      (∀ i j, (indexedCut (r := 7) (w := 6) (by omega) B m).Adj i j ↔ Bare G (f i) (f j)) ∧
      (∀ i : Fin 7, f (cutIndex (r := 7) (w := 6) (by omega) (.inl i)) = o i) ∧
      (∀ j, f (insideLabel (r := 7) (w := 6) (by omega) j) ∈ e.J ∩ H) ∧
      (∀ x ∈ e.J ∩ H, ∃ j, f (insideLabel (r := 7) (w := 6) (by omega) j) = x)

def RankElevenLabeledLowCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  RankElevenPhysicalLowCuts G ∧ ((∀ y ∈ H, bareDegree G y ≤ 9) →
    ∀ p ∈ H, bareDegree G p = 9 → spokes G H p = 7 → RankElevenNineSevenProjection G H p)

theorem rank_eleven_original_labeled_low_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 11) : RankElevenLabeledLowCuts G := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  have hH : H.card = 13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have hs (y : Fin 67) (hy : y ∈ H) : spokes G H y ≤ 7 := by
    have h8 := ctx.spokesCap y hy
    by_contra! hBig
    have hm : y ∈ isolates G H := mem_filter.mpr ⟨hy,by omega⟩
    have hz := rank_eleven_no_eight_spokes ctx hH ha
    have hp := card_pos.mpr ⟨y,hm⟩
    omega
  exact ⟨rank_eleven_original_physical_low_cuts hG hc hn ha,
    fun hg _ hp h9 h7 => rooted_nine_seven_crossing_projection ctx hH ha hg hs hp h9 h7⟩

def RankTwelveMixedPoolCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  RankTwelvePrivatePoolCuts G ∧
  (∀ S : Finset (Fin 67), S ⊆ H → G.IsIndepSet S →
    let hit := (univ \ H).filter (fun z => ∃ v ∈ S, G.Adj v z)
    (S.card = 8 → 38 ≤ hit.card) ∧ (S.card = 9 → 43 ≤ hit.card) ∧
    (S.card = 10 → 48 ≤ hit.card) ∧ (S.card = 11 → 51 ≤ hit.card)) ∧
  ((H.filter (fun z => spokes G H z = 8)).card = 3 → (∀ z ∈ H, bareDegree G z ≤ 9) →
    ∀ x ∈ H, bareDegree G x = 9 → spokes G H x = 7 →
      PureAt G x ∧
      (∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ bareRow G x ∩ H ⊆ e.J ∧
        e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        e.deficit + e.lowExcess ≤ 1 ∧ e.raw ≤ 89) ∧
      ((∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z = 2) →
        3 ≤ (AfterIsolation.highBarePrivateFiber G H x).card))

theorem rank_twelve_original_mixed_pool_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelveMixedPoolCuts G :=
  ⟨rank_twelve_original_private_pool_cuts hG hc hn ha,
    fun _ hS hi => Reservoir.large_high_support_low_domination hG hn ha.le hc hS hi,
    rank_twelve_original_mixed_nine_seven_cuts hG hc hn ha⟩

theorem safe_fourteen_of_thirteen_high_remaining_mixed_pool_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenJointRootCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenLabeledLowCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMixedPoolCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_private_pool_cuts excludeTen
    (fun F hF hH hn ha _ => excludeEleven F hF hH hn ha (rank_eleven_original_labeled_low_cuts hF hH hn ha))
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_mixed_pool_cuts hF hH hn ha))
    hG hHigh

theorem transversal_of_thirteen_high_remaining_mixed_pool_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenJointRootCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenLabeledLowCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMixedPoolCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_mixed_pool_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_eleven_original_labeled_low_cuts
#print axioms rank_twelve_original_mixed_pool_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_mixed_pool_cuts
#print axioms transversal_of_thirteen_high_remaining_mixed_pool_cuts
end Erdos151.Order67
