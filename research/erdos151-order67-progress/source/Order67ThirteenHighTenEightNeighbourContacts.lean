import Order67ThirteenHighTenEightNeighbourWeights
import Order67ThirteenHighTenOneHighNonbareLowBudget
import Order67ThirteenHighTenThinNonbareLowBudget

/-! The eight high neighbours of a grade-ten pivot send at most fourteen bare contacts
to the four other highs, besides the eight contacts with the pivot. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open scoped Classical

theorem eight_neighbour_row_score {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (hHigh : ∀ z ∈ H, 6 ≤ bareDegree G z) (hy : y ∈ H) (hp : 1 ≤ bareContacts G H y) :
    2*(2*(bareDegree G y-5)+(ordinaryContacts G (lows H) y-purity G y)) ≤ 26+bareContacts G H y := by
  let a := bareContacts G H y
  let b := bareDegree G y
  obtain ⟨hAB,hB,hFive,_,hLow⟩ := initial_high_caps ctx hH ha hy
  have hb6 := hHigh y hy
  by_cases h1 : bareContacts G H y=1
  · have hb8 : bareDegree G y ≤ 8 := by omega
    have hs := (one_high_low_score ctx ha hy hb6 hb8 h1).1
    have hp1 : purity G y ≤ 1 := by unfold purity; split <;> decide
    omega
  by_cases h3 : bareContacts G H y ≤ 3
  · have hs := thin_high_low_score ctx ha hb6 (hFive (by omega)) h3
      (fun hh => grade_nine_pure_of_at_most_three_high_bare_contacts ctx ha
        (fun z hz => (by decide : 5 ≤ 6).trans (hHigh z hz)) hh h3)
    have hp1 : purity G y ≤ 1 := by unfold purity; split <;> decide
    omega
  split_ifs at hLow <;> omega

theorem rank_ten_original_eight_neighbours_contact_bound {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      bareHighExcess G H (bareRow G x) ≤ 12 ∧
      (∑ y ∈ H.filter (Bare G x), bareContacts G H y) ≤ 22 ∧
      (∑ y ∈ H.filter (Bare G x), bareContacts G (H \ insert x (H.filter (Bare G x))) y) ≤ 14 := by
  intro H x hx10 hx8
  let P := H.filter (Bare G x)
  let J := bareRow G x
  let E := bareHighExcess G H J
  let s (y : Fin 67) := 2*(bareDegree G y-5)+(ordinaryContacts G (lows H) y-purity G y)
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hxH : x ∈ H := by by_contra hh; have := hLow x hh; omega
  have hHigh (y : Fin 67) (hy : y ∈ H) : 6 ≤ bareDegree G y := (mem_filter.mp hy).2
  have hPc : P.card=8 := hx8
  have hPJ : J ∩ H = P := by ext z; simp [J,P,bareRow,and_comm]
  have hi : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have hO : (H \ J).card=5 := by
    have hh := card_sdiff_add_card_inter H J
    rw [inter_comm,hPJ,hPc,hH] at hh
    omega
  have hCross (y : Fin 67) (hy : y ∈ P) : bareContacts G (H \ J) y = bareContacts G H y := by
    have hyJH : y ∈ J ∩ H := by rw [hPJ]; exact hy
    have hyJ := (mem_inter.mp hyJH).1
    have hZ : bareContacts G (H ∩ J) y=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      (fun z hz => hi hyJ (mem_inter.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1))
    simpa only [hZ,add_zero] using bareContacts_partition (G := G) (I := H) (H := J) y
  have hcSum := sum_congr rfl hCross
  rw [sum_bareContacts_comm] at hcSum
  have hOver := sum_le_sum (s := H \ J) (fun z _ =>
    (by omega : bareContacts G P z ≤ 2+(bareContacts G P z-2)))
  rw [sum_add_distrib,sum_const,smul_eq_mul,hO,hcSum] at hOver
  have hE : (∑ z ∈ H \ J,(bareContacts G P z-2)) = E := by simp only [E,bareHighExcess,hPJ]
  rw [hE] at hOver
  have hs := (eight_high_neighbourhood_weights ctx hH ha hHigh hx10 hx8 2
    (fun i => 2*(bareDegree G i-5)+G.degree i) s (fun _ _ => Nat.le_add_right _ _)
    (fun _ _ => by dsimp [s]; omega)).2.2
  change 2*(15+E)+60 ≤ ∑ y ∈ P,s y at hs
  have hStep (y : Fin 67) (hy : y ∈ P) : 2*s y ≤ 26+bareContacts G H y := by
    have hb := (mem_filter.mp hy).2
    exact eight_neighbour_row_score ctx hH ha hHigh (mem_filter.mp hy).1
      (card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,hb.1.symm,fun ⟨v,h₁,h₂⟩ => hb.2 ⟨v,h₂,h₁⟩⟩⟩)
  have hTwo := sum_le_sum hStep
  have hRhs : (∑ y ∈ P,(26+bareContacts G H y))=26*8+∑ y ∈ P,bareContacts G H y := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,hPc]
  rw [← mul_sum,hRhs] at hTwo
  let Q := H \ insert x P
  have hxQ : x ∉ Q := fun hh => (mem_sdiff.mp hh).2 (mem_insert_self _ _)
  have hPer (y : Fin 67) (hy : y ∈ P) : bareContacts G Q y+1 ≤ bareContacts G H y := by
    have hb := (mem_filter.mp hy).2
    have hPivot : Bare G y x := ⟨hb.1.symm,fun ⟨v,h₁,h₂⟩ => hb.2 ⟨v,h₂,h₁⟩⟩
    have hSub : insert x (Q.filter (Bare G y)) ⊆ H.filter (Bare G y) := insert_subset
      (mem_filter.mpr ⟨hxH,hPivot⟩) (filter_subset_filter (Bare G y) sdiff_subset)
    have hh := card_le_card hSub
    rw [card_insert_of_notMem (fun hh => hxQ (mem_filter.mp hh).1)] at hh
    exact hh
  have hAll := sum_le_sum hPer
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,hPc] at hAll
  change E ≤ 12 ∧ (∑ y ∈ P,bareContacts G H y) ≤ 22 ∧ (∑ y ∈ P,bareContacts G Q y) ≤ 14
  have count (e score total other : ℕ) (h₁ : total ≤ 10+e) (h₂ : 2*(15+e)+60 ≤ score)
      (h₃ : 2*score ≤ 208+total) (h₄ : other+8 ≤ total) :
      e ≤ 12 ∧ total ≤ 22 ∧ other ≤ 14 := by omega
  exact count E (∑ y ∈ P,s y) _ _ hOver hs hTwo hAll

#print axioms eight_neighbour_row_score
#print axioms rank_ten_original_eight_neighbours_contact_bound
end Erdos151.Order67.RankTenJoint
