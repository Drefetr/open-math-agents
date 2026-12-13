import Order67ThirteenHighTenEightNeighbourSaturation

/-! A shortage at an outside high and each odd neighbour degree consume the same integer slack in the top row. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_original_eight_neighbours_shortage_and_parity {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      let P := H.filter (Bare G x)
      bareHighExcess G H (bareRow G x)=12 →
      (∑ z ∈ H \ bareRow G x,(2-bareContacts G P z)) +
        (P.filter fun y => bareContacts G H y % 2=1).card +
        2*(∑ y ∈ P,(ordinaryContacts G (lows H) y-purity G y)) ≤ 122 := by
  intro H x hx10 hx8 P hE
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have hPc : P.card=8 := hx8
  have hxH : x ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  let d (z : Fin 67) := bareContacts G H z
  let b (z : Fin 67) := bareDegree G z-5
  let l (z : Fin 67) := ordinaryContacts G (lows H) z-purity G z
  let s (z : Fin 67) := 2*(2*b z+l z)
  have hd1 (y : Fin 67) (hy : y ∈ P) : 1≤d y := card_pos.mpr ⟨x,mem_filter.mpr
    ⟨hxH,RankTwelveCrossing.flipBare (mem_filter.mp hy).2⟩⟩
  have hRow (y : Fin 67) (hy : y ∈ P) : s y ≤ 26+d y := eight_neighbour_row_score ctx hH ha
    (fun _ hz => (mem_filter.mp hz).2) (mem_filter.mp hy).1 (hd1 y hy)
  have hB := ((rank_ten_original_eight_neighbours_grade_budget hG hc hn ha x hx10 hx8).2 hE).1
  change (∑ y ∈ P,b y)=27 at hB
  let J := bareRow G x
  have hi : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have he : J ∩ H=P := by ext z; simp [J,P,bareRow,and_comm]
  let A := H \ J
  have hAc : A.card=5 := by
    have hs := card_sdiff_add_card_inter H J
    rw [inter_comm,he,hPc,hH] at hs
    change (H \ J).card=5
    omega
  have hRowA (y : Fin 67) (hy : y ∈ P) : bareContacts G A y=bareContacts G H y := by
    have hyJ := (mem_inter.mp (he.symm ▸ hy)).1
    have h0 : bareContacts G (H ∩ J) y=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      (fun z hz => hi hyJ (mem_inter.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1))
    simpa only [h0,add_zero] using bareContacts_partition (G := G) (I := H) (H := J) y
  have hcSum := sum_congr rfl hRowA
  rw [sum_bareContacts_comm] at hcSum
  change (∑ z ∈ A,bareContacts G P z) = ∑ y ∈ P,d y at hcSum
  have hexc : (∑ z ∈ A,(bareContacts G P z-2))=12 := by
    change (∑ z ∈ A,(bareContacts G (J ∩ H) z-2))=12 at hE
    rwa [he] at hE
  have balance (z : Fin 67) (_ : z ∈ A) :
      bareContacts G P z + (2-bareContacts G P z) = 2+(bareContacts G P z-2) := by omega
  have total := sum_congr rfl balance
  simp only [sum_add_distrib,sum_const,smul_eq_mul,hAc,hcSum,hexc] at total
  have par (y : Fin 67) (hy : y ∈ P) : s y + (if d y % 2=1 then 1 else 0) ≤ 26+d y := by
    have hb := hRow y hy
    dsimp only [s] at *
    split <;> omega
  have hp := sum_le_sum par
  have hOdd : (∑ y ∈ P,(if d y%2=1 then 1 else 0)) = (P.filter fun y => d y%2=1).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hs : (∑ y ∈ P,s y) = 2*(2*27+∑ y ∈ P,l y) := by
    dsimp only [s]
    rw [← mul_sum,sum_add_distrib,← mul_sum,hB]
  simp only [sum_add_distrib,sum_const,smul_eq_mul,hPc,hs,hOdd] at hp
  change (∑ z ∈ A,(2-bareContacts G P z))+(P.filter fun y => d y%2=1).card+2*(∑ y ∈ P,l y) ≤ 122
  omega

#print axioms rank_ten_original_eight_neighbours_shortage_and_parity
end Erdos151.Order67.RankTenJoint
