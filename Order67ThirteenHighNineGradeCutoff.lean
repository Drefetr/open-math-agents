import Order67ThirteenHighNeighbourProfilesCutoff
import Order67ThirteenHighTenNoGradeTen
import Order67ThirteenHighTenNineThreeEndpoint

/-! At independence ten only the maximum-grade-nine problem remains. -/
namespace Erdos151.Order67
open Finset SimpleGraph TenSlack
open ManyHigh (bareRow)
open scoped Classical

def RankTenNineGrade (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
  PrivateDegreeRows G H ∧ (∀ v, bareDegree G v≤9) ∧
    ∀ y, bareDegree G y=9 → bareContacts G H y=3 →
      let I := bareRow G y
      ∃ e : LocalEndpoint.Endpoint G H I, e.J.card=10 ∧ e.width=5 ∧ I∩H ⊆ e.J ∧ y∉e.J ∧
        8≤bareContacts G e.J y ∧ 44≤∑ z∈e.J∩H,bareDegree G z

theorem rank_ten_original_nine_grade {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13)
    (ha : G.indepNum=10) : RankTenNineGrade G := by
  unfold RankTenNineGrade
  intro H
  obtain ⟨rows,cap⟩ := rank_ten_original_no_grade_ten hG hc hn ha
  refine ⟨rows,cap,?_⟩
  intro y gy dy
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  exact nine_three_endpoint c ha cap (mem_filter.mpr ⟨mem_univ _,by omega⟩) gy dy

#print axioms rank_ten_original_nine_grade

theorem safe_fourteen_of_thirteen_high_remaining_nine_grade
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → MaximumSpokeBound F → RankTenNineGrade F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → RankElevenRetention F → RankElevenNoTen F → MaximumSpokeBound F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  exact safe_fourteen_of_thirteen_high_remaining_neighbour_profiles
    (fun F hf hh hn ha b c _ q t sat six _ _ _ _ _ maxSp =>
      excludeTen F hf hh hn ha b c.1 q t sat six maxSp (rank_ten_original_nine_grade hf hh hn ha))
    excludeEleven hG hc


theorem transversal_of_thirteen_high_remaining_nine_grade
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → MaximumSpokeBound F → RankTenNineGrade F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → RankElevenRetention F → RankElevenNoTen F → MaximumSpokeBound F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_nine_grade excludeTen excludeEleven hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_nine_grade
#print axioms transversal_of_thirteen_high_remaining_nine_grade
end Erdos151.Order67
