import Order67ThirteenHighTenNineComplementIndependent
import Order67ThirteenHighTenNineIndependentComplement
import Order67ThirteenHighTenNineHistogramTransfer
import Order67ThirteenHighTenNineColumnTotals
import Order67ThirteenHighTenNinePhysicalRowScores
import Order67ThirteenHighTenRootedTenExcluded

/-! All nine-neighbour grade-ten roots are excluded using the degrees of the three other high columns. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem rank_ten_original_grade_ten_high_contacts_le_eight {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun j => 6 ≤ bareDegree G j
    ∀ x, bareDegree G x = 10 → bareContacts G H x ≤ 8 := by
  intro H x hx10
  by_contra! hLarge
  have hTop := rank_ten_original_bare_high_contacts_le_nine hG hc hn ha x
  change bareContacts G H x ≤ 9 at hTop
  have hx9 : bareContacts G H x = 9 := by omega
  let P := H.filter (Bare G x)
  let Q := H \ insert x P
  let a := bareContacts G H
  let n := nineHistogramCell P a
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! ht
    exact hv (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have hHigh (z : Fin 67) (hz : z ∈ H) : 6 ≤ bareDegree G z := (mem_filter.mp hz).2
  have hX := rank_ten_original_nine_neighbours_complement_independent hG hc hn ha x hx10 hx9
  obtain ⟨h2,h3⟩ := rank_ten_original_nine_neighbours_independent_complement hG hc hn ha x hx10 hx9 hX
  change 3 ≤ n 2 at h2
  change (P.filter (fun z => 3≤a z)).card ≤ 1 at h3
  obtain ⟨hxH,hPc,_,_,_,_,_,_,_,_,hRows⟩ := next_high_contact_root_row_profile ctx hH ha hHigh hx10 hx9
  change P.card = 9 at hPc
  have hA (z : Fin 67) (hz : z ∈ P) : 1 ≤ a z ∧ a z ≤ 4 := by
    have he := (mem_filter.mp hz).2
    exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,⟨he.1.symm,fun ⟨t,hu,hv⟩ => he.2 ⟨t,hv,hu⟩⟩⟩⟩,(hRows z hz).2.1⟩
  obtain ⟨hN,hTotal,hEx,hHist,hSum⟩ := nine_histogram_transfer hPc a hA
  change n 1+n 2+n 3+n 4=9 at hN
  change (∑ z ∈ P,a z) = n 1+2*n 2+3*n 3+4*n 4 at hTotal
  change (∑ z ∈ P,(a z-2)) = n 3+2*n 4 at hEx
  change (P.filter (fun z => 3≤a z)).card=n 3+n 4 at hHist
  obtain ⟨d,f,g,hd,hf,hg,hColumns,hE,hGrade⟩ := nine_high_column_totals ctx hH ha hHigh hx10 hx9 hX
  let C := nineColumnCeiling d+nineColumnCeiling f+nineColumnCeiling g
  let X := n 3+2*n 4
  change (∑ z ∈ P,a z) = 9+d+f+g at hColumns
  change (∑ z ∈ Q,bareDegree G z) ≤ C at hGrade
  have hCount : d+f+g = n 2+2*n 3+3*n 4 := by omega
  obtain ⟨w,hw⟩ := nine_histogram_weight hd hf hg h2 (by omega) (by omega) hCount
  let s := nineRowScore C X w
  have hPay := (nine_high_neighbourhood_weight ctx hH ha hHigh hx10 hx9 w (fun z => s (a z)) (fun y hy =>
    nine_neighbour_physical_grade_score ctx hH ha hHigh hx10 hx9 hX hy hGrade hEx w)).2
  rw [hE] at hPay
  change w*(14+(7+(d-2)+(f-2)+(g-2)))+74 ≤ ∑ z ∈ P,s (a z) at hPay
  have hAll := hSum s
  change (∑ z ∈ P,s (a z)) = n 1*s 1+n 2*s 2+n 3*s 3+n 4*s 4 at hAll
  have hStrict := of_decide_eq_true hw
  change (9-n 2-n 3-n 4)*s 1+n 2*s 2+n 3*s 3+n 4*s 4 < w*(21+(d-2)+(f-2)+(g-2))+74 at hStrict
  rw [show 9-n 2-n 3-n 4=n 1 by omega] at hStrict
  have hK : 14+(7+(d-2)+(f-2)+(g-2)) = 21+(d-2)+(f-2)+(g-2) := by omega
  rw [hK,hAll] at hPay
  exact (Nat.not_lt_of_ge hPay) hStrict

#print axioms rank_ten_original_grade_ten_high_contacts_le_eight
end Erdos151.Order67.RankTenJoint
