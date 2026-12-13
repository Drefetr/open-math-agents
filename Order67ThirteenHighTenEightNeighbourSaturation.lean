import Order67ThirteenHighTenEightNeighbourContacts

/-! The eight high neighbours have at most 27 total grade units above five.
At maximum high excess their total is exact, with at most one low-score unit to spare. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_original_eight_neighbours_grade_budget {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x, bareDegree G x = 10 → bareContacts G H x = 8 →
      let P := H.filter (Bare G x)
      let B := ∑ y ∈ P, (bareDegree G y-5)
      let L := ∑ y ∈ P, (ordinaryContacts G (lows H) y - purity G y)
      B ≤ 27 ∧ (bareHighExcess G H (bareRow G x) = 12 → B = 27 ∧ 60 ≤ L ∧ L ≤ 61) := by
  intro H x hx10 hx8 P B L
  let b (y : Fin 67) := bareDegree G y-5
  let l (y : Fin 67) := ordinaryContacts G (lows H) y - purity G y
  let E := bareHighExcess G H (bareRow G x)
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hBig
    exact hz (mem_filter.mpr ⟨mem_univ _,hBig⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have hHigh (z : Fin 67) (hz : z ∈ H) : 6 ≤ bareDegree G z := (mem_filter.mp hz).2
  have hxH : x ∈ H := by by_contra hh; have := hLow x hh; omega
  have hPc : P.card=8 := hx8
  have hWeight (w : Nat) : w*(15+E)+60 ≤ w*B+L := by
    have hw := (eight_high_neighbourhood_weights ctx hH ha hHigh hx10 hx8 w
      (fun y => w*b y+G.degree y) (fun y => w*b y+l y)
      (fun _ _ => Nat.le_add_right _ _) (fun _ _ => by dsimp [l,b]; omega)).2.2
    change w*(15+E)+60 ≤ ∑ y ∈ P,(w*b y+l y) at hw
    rw [sum_add_distrib,← mul_sum] at hw
    exact hw
  have hRows (y : Fin 67) (hy : y ∈ P) : 2*(2*b y+l y) ≤ 26+bareContacts G H y := by
    have hb := (mem_filter.mp hy).2
    exact eight_neighbour_row_score ctx hH ha hHigh (mem_filter.mp hy).1
      (card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,⟨hb.1.symm,fun ⟨v,h₁,h₂⟩ => hb.2 ⟨v,h₂,h₁⟩⟩⟩⟩)
  have hSum := sum_le_sum hRows
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,hPc] at hSum
  have hTot := (rank_ten_original_eight_neighbours_contact_bound hG hc hn ha x hx10 hx8).2.1
  change (∑ y ∈ P,bareContacts G H y) ≤ 22 at hTot
  change 2*(2*B+L) ≤ 8*26+∑ y ∈ P,bareContacts G H y at hSum
  have h0 := hWeight 0
  have h4 := hWeight 4
  refine ⟨by omega,?_⟩
  intro hE
  change E=12 at hE
  omega

#print axioms rank_ten_original_eight_neighbours_grade_budget
end Erdos151.Order67.RankTenJoint
