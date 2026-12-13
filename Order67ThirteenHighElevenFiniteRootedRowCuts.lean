import Order67ThirteenHighElevenRootedNineSevenOriginalFiniteRowsLuna
import Order67ThirteenHighSuppliedProfilesCutoff

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankTwelveSupport
open scoped Classical

def RankElevenFiniteRootedRowCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
  RankElevenSuppliedProfileCuts G ∧ ((∀ y ∈ H, bareDegree G y≤9) →
    ∀ p ∈ H, bareDegree G p=9 → spokes G H p=7 →
      ∃ (f : Fin 13 ↪ Fin 67) (F : SimpleGraph (Fin 13)), univ.map f=H ∧
        (∀ i j, F.Adj i j ↔ Bare G (f i) (f j)) ∧
        ∀ y ∈ H, bareDegree G y=9 → ∃ i S n, f i=y ∧ rootedFiniteRawRowTestBool F i S n=true)

theorem rank_eleven_original_finite_rooted_row_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=11) : RankElevenFiniteRootedRowCuts G := by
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
  exact ⟨rank_eleven_original_supplied_profile_cuts hG hc hn ha,
    fun hg _ hp h9 h7 => original_rooted_grade_nines_have_finite_rows ctx hH ha hg hs hp h9 h7⟩

#print axioms rank_eleven_original_finite_rooted_row_cuts
end Erdos151.Order67
