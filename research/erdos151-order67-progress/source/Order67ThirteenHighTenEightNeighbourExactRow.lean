import Order67ThirteenHighTenEightNeighbourSaturation

/-! At excess twelve the pivot row has effective sum 63, raw sum 77 and two grade-five lows. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (effective)
open scoped Classical

theorem rank_ten_original_eight_neighbours_exact_row {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x, bareDegree G x = 10 → bareContacts G H x = 8 →
      let J := bareRow G x
      bareHighExcess G H J = 12 →
      effective G J = 63 ∧ (∑ z ∈ J, bareDegree G z) = 77 ∧
      (∑ y ∈ univ \ J, (bareContacts G J y - 2)) = 14 ∧
      (J \ H).card = 2 ∧ ∀ l ∈ J \ H, bareDegree G l = 5 := by
  intro H x hx10 hx8 J hE
  let P := H.filter (Bare G x)
  have hH : H.card = 13 := hc
  have hxl (l : Fin 67) (hl : l ∉ H) : bareDegree G l ≤ 5 := by
    by_contra! hh
    exact hl (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hxl,fun z _ => bare_low_spokes_le_eight hG hn hxl z⟩
  have hPc : P.card=8 := hx8
  have hJc : J.card=10 := (TwelveHighUpper.bare_row_card x).trans hx10
  have hPJ : J ∩ H = P := by ext z; simp [J,P,bareRow,and_comm]
  have hxH : x ∈ H := by by_contra hh; have := hxl x hh; omega
  have hxO : x ∈ H \ J := mem_sdiff.mpr ⟨hxH,fun hv => (mem_filter.mp hv).2.1.ne rfl⟩
  have hL := card_sdiff_add_card_inter J H
  rw [hPJ,hPc,hJc] at hL
  have hLc : (J \ H).card = 2 := by omega
  have hB := ((rank_ten_original_eight_neighbours_grade_budget hG hc hn ha x hx10 hx8).2 hE).1
  change (∑ z ∈ P,(bareDegree G z - 5)) = 27 at hB
  have hGrades (z : Fin 67) (hz : z ∈ P) : bareDegree G z = 5+(bareDegree G z-5) := by
    have hh : 6 ≤ bareDegree G z := (mem_filter.mp (mem_filter.mp hz).1).2
    omega
  have hPG : (∑ z ∈ P,bareDegree G z) = 67 := by
    rw [sum_congr rfl hGrades,sum_add_distrib,sum_const,smul_eq_mul,hPc,hB]
  have hPart : J \ H ∪ P = J := by rw [← hPJ]; ext z; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  have hDis : Disjoint (J \ H) P := disjoint_left.mpr (fun z hz hp => (mem_sdiff.mp hz).2 (mem_filter.mp hp).1)
  have hRaw : (∑ z ∈ J,bareDegree G z) = (∑ z ∈ J \ H,bareDegree G z)+67 := by
    calc
      _ = ∑ z ∈ (J \ H ∪ P),bareDegree G z := by rw [hPart]
      _ = _ := by rw [sum_union hDis,hPG]
  have hLow (z : Fin 67) (hz : z ∈ J \ H) : bareDegree G z ≤ 5 := hxl z (mem_sdiff.mp hz).2
  have hLL := sum_le_sum hLow
  rw [sum_const,smul_eq_mul,hLc] at hLL
  have hi : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have hEff := effective_floor_at_local_ten hG hn hi (ordinary_local_of_maximum_independent hi (hJc.trans ha.symm)) hJc
  change 63 ≤ effective G J at hEff
  have hJroot : bareContacts G J x=10 := by
    change (J.filter (Bare G x)).card=10
    have hall (z : Fin 67) (hz : z ∈ J) : Bare G x z := (mem_filter.mp hz).2
    rw [filter_eq_self.mpr hall,hJc]
  have hProot : bareContacts G (J ∩ H) x=8 := by
    rw [hPJ]
    change (P.filter (Bare G x)).card=8
    rw [filter_eq_self.mpr (fun _ hz => (mem_filter.mp hz).2),hPc]
  have hCharge := (rooted_high_charge (G := G) (H := H) (I := J) (bareContacts G J)
    (fun _ _ => card_le_card (filter_subset_filter _ inter_subset_left)) hxO hJroot.ge).2
  rw [hE,hProot] at hCharge
  have heq := bareDegree_sum_eq_effective_add_excess hi
  change (∑ z ∈ J,bareDegree G z) = effective G J + ∑ y ∈ univ \ J,(bareContacts G J y-2) at heq
  refine ⟨by omega,by omega,by omega,hLc,?_⟩
  have heqLow : (∑ z ∈ J \ H,bareDegree G z) = ∑ _z ∈ J \ H,5 := by
    rw [sum_const,smul_eq_mul,hLc]
    omega
  exact (sum_eq_sum_iff_of_le hLow).mp heqLow

#print axioms rank_ten_original_eight_neighbours_exact_row
end Erdos151.Order67.RankTenJoint
