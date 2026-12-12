import Order67ThirteenHighElevenBatchFiveGradeTenLastShape
import Order67ThirteenHighOrdinaryProbeFloors
import Order67ThirteenHighElevenLocalTenPureNineCap

/-! Two ordinary blockers per outside high force the actual central ten to be local. -/
namespace Erdos151.Order67.RankElevenLastShape
open Finset SimpleGraph
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem centre_local_and_three_nines {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 11) {p : Fin 67}
    (hpH : p ∈ H) (hp : bareDegree G p = 10) :
    let A := bareRow G p
    let D := A ∩ H
    D.card = 6 → (∀ z ∈ D, bareDegree G z ≤ 9) →
    (∀ y ∈ H, y ≠ p → y ∉ D → 2 ≤ (D.filter (G.Adj y)).card) →
    OrdinaryLocal G A ∧ 51 ≤ ∑ z ∈ D, bareDegree G z ∧
      3 ≤ (D.filter (fun z => bareDegree G z = 9)).card := by
  intro A D h6 hCap hBlock
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) p)
  have hA : A.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp
  have hN (z : Fin 67) (hz : z ∈ A) : G.Adj p z := (mem_filter.mp hz).2.1
  obtain ⟨hOut,_,_,hCases,_⟩ := LocalEndpoint.ordinary_probe_floor ctx (ha.le.trans (by decide))
    (show 7 ≤ A.card by omega) hN e
  have hs := e.size
  change e.J.card = A.card + e.steps at hs
  have hUpper := e.independent.card_le_indepNum.trans_eq ha
  have hLost := (enlargement_chain_bounds e.chain.toEnlargementChain).2.1
  change (A \ e.J).card ≤ e.steps at hLost
  have hSelected : e.J ∩ H ⊆ D := by
    intro y hy
    obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
    by_contra hyD
    have hyp : y ≠ p := fun he => hOut (he ▸ hyJ)
    have hSub : D.filter (G.Adj y) ⊆ A \ e.J := by
      intro z hz
      obtain ⟨hzD,he⟩ := mem_filter.mp hz
      exact mem_sdiff.mpr ⟨(mem_inter.mp hzD).1,fun hzJ => e.independent hyJ hzJ he.ne he⟩
    have h2 := (hBlock y hyH hyp hyD).trans (card_le_card hSub)
    omega
  have hCount := card_le_card hSelected
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ e.J ∩ H, bareDegree G z at hRaw
  have hTop := sum_le_sum (s := e.J ∩ H) (fun z hz => hCap z (hSelected hz))
  rw [sum_const,smul_eq_mul] at hTop
  have hDiv := card_sdiff_add_card_inter e.J H
  have hFloor := e.raw_root_floor ctx hpH hOut
  have ht := e.bare_row_bounds.2.2.2
  rw [hp] at ht
  have hTen : e.J.card = 10 := by
    rcases hCases with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> omega
  have heq : A = e.J := by
    apply eq_of_subset_of_card_le
    · exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show (A \ e.J).card = 0 by omega))
    · omega
  have hRawD : e.raw ≤ 20 + ∑ z ∈ D, bareDegree G z := by
    change e.raw ≤ 20 + ∑ z ∈ A ∩ H, bareDegree G z
    rw [heq]
    have h6' : (e.J ∩ H).card = 6 := heq ▸ h6
    omega
  have hCapSum := sum_le_sum (s := D) (fun z hz =>
    show bareDegree G z ≤ 8 + (if bareDegree G z = 9 then 1 else 0) from by
      have h := hCap z hz
      split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,h6,sum_boole] at hCapSum
  have hf : e.floor = 63 := by simp [Endpoint.floor,hTen]
  have hpure := centre_spokes hRawD (by omega) hCapSum
  exact ⟨heq.symm ▸ e.isLocal,hpure⟩

#print axioms centre_local_and_three_nines
end Erdos151.Order67.RankElevenLastShape
