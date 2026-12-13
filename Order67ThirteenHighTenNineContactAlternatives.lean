import Order67ThirteenHighTenNineIndependentComplement
import Order67ThirteenHighTenNineNonindependentComplement
import Order67ThirteenHighTenNineLeafExcluded

/-! The number of two-contact rows detects ordinary independence of the four other highs. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem rank_ten_original_nine_neighbours_ordinary_independence_iff {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun j => 6 ≤ bareDegree G j
    ∀ x, bareDegree G x = 10 → bareContacts G H x = 9 →
      let P := H.filter (Bare G x)
      let n := (P.filter fun y => bareContacts G H y = 2).card
      (G.IsIndepSet ((H \ P : Finset (Fin 67)) : Set (Fin 67)) ↔ 3 ≤ n) ∧ n ≠ 2 ∧
        ∃ y ∈ P, 2 ≤ bareContacts G H y := by
  intro H x hx10 hx9 P n
  have hi := rank_ten_original_nine_neighbours_independent_complement hG hc hn ha x hx10 hx9
  have he := rank_ten_original_nine_neighbours_nonindependent_complement hG hc hn ha x hx10 hx9
  have hHit := rank_ten_original_nine_neighbours_have_another_contact hG hc hn ha x hx10 hx9
  by_cases hI : G.IsIndepSet ((H \ P : Finset (Fin 67)) : Set (Fin 67))
  · have h3 : 3 ≤ n := (hi hI).1
    exact ⟨⟨fun _ => h3,fun _ => hI⟩,by omega,hHit⟩
  · have h1 : n ≤ 1 := (he hI).2.1
    exact ⟨⟨fun h => (hI h).elim,fun h => (by omega : False).elim⟩,by omega,hHit⟩

#print axioms rank_ten_original_nine_neighbours_ordinary_independence_iff
end Erdos151.Order67.RankTenJoint
