import Order67OrdinaryMissedSetTransfer
import Order67ThirteenHighTenEightNeighbourExactRow

/-! Distinct ordinary low neighbours of a high support within two of the independence number. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

theorem original_high_support_two_below_ordinary_coverage {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) {S : Finset (Fin 67)}
    (hi : G.IsIndepSet S) (ha : G.indepNum ≤ S.card+2) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    S ⊆ H →
    let D := (univ \ S).filter fun z => ∀ v ∈ S, ¬G.Adj v z
    let hits := (univ \ H).filter fun z => ∃ v ∈ S, G.Adj v z
    D.card≤8 ∧ 46+(D ∩ H).card≤hits.card := by
  intro H hSH D hits
  have hDis : Disjoint S D := disjoint_left.mpr fun v hv hD => (mem_sdiff.mp (mem_filter.mp hD).1).2 hv
  have h8 := ordinary_missed_set_le_eight_of_rank_gap_two hG hi ha hDis
    (fun v hv z hz => (mem_filter.mp hz).2 v hv)
  have hCov := low_ordinary_coverage_of_missed_bound hSH h8
  have hH : H.card=13 := hc
  have hl : (univ \ H).card=54 := by simp [card_sdiff_of_subset (subset_univ H),hH]
  change (univ \ H).card+(D ∩ H).card≤hits.card+8 at hCov
  exact ⟨h8,by omega⟩

theorem rank_ten_original_eight_high_pivot_ordinary_coverage {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (ha : G.indepNum=10) (x : Fin 67) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    let P := H.filter (Bare G x)
    bareContacts G H x=8 →
    let D := (univ \ P).filter fun z => ∀ v ∈ P, ¬G.Adj v z
    let hits := (univ \ H).filter fun z => ∃ v ∈ P, G.Adj v z
    D.card≤8 ∧ 46+(D ∩ H).card≤hits.card := by
  intro H P h8
  have hSub : P ⊆ ManyHigh.bareRow G x := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have hI : G.IsIndepSet P := by
    intro i hi j hj hne
    exact TwelveHighUpper.bare_row_independent (G:=G) x (hSub hi) (hSub hj) hne
  exact original_high_support_two_below_ordinary_coverage hG hc hI
    (show G.indepNum≤P.card+2 by change P.card=8 at h8; omega) (filter_subset _ _)

#print axioms original_high_support_two_below_ordinary_coverage
#print axioms rank_ten_original_eight_high_pivot_ordinary_coverage
end Erdos151.Order67
