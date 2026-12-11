import Order67ThirteenHighTwelveEightTenProfile
import Order67ThirteenHighTwelveExclusiveCoverage

/-! The family of eight-spoke tens has a low supply controlled by its exterior high edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows)

open Classical in
theorem rank_twelve_eight_ten_terminal_outside_bound
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (hKeep : bareRow G v ∩ H ⊆ J) (hJ6 : (J ∩ H).card = 6)
    (hCount : 6 ≤ (J ∩ eightTenHighs G H).card + spokeDeficit G H J) :
    bareContacts G (H \ eightTenHighs G H) v ≤ spokeDeficit G H J := by
  let P := eightTenHighs G H
  let S := J ∩ H
  have hPH : P ⊆ H := filter_subset _ _
  have hSub : (H \ P).filter (Bare G v) ⊆ S \ P := by
    intro x hx
    obtain ⟨hxH,hxP⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    have hvx := (mem_filter.mp hx).2
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvx⟩,hxH⟩),hxH⟩,hxP⟩
  have hc := card_le_card hSub
  change bareContacts G (H \ P) v ≤ (S \ P).card at hc
  have he : S ∩ P = J ∩ P := by
    ext x
    simp only [S,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨hJ,hP⟩ => ⟨⟨hJ,hPH hP⟩,hP⟩⟩
  have h := card_sdiff_add_card_inter S P
  change S.card = 6 at hJ6
  change 6 ≤ (J ∩ P).card + spokeDeficit G H J at hCount
  rw [he,hJ6] at h
  change bareContacts G (H \ P) v ≤ spokeDeficit G H J
  omega

open Classical in
theorem rank_twelve_eight_ten_family_supply
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hNoQ : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7) :
    let P := eightTenHighs G H
    let F := P.biUnion (exclusiveLows G H)
    4 * P.card + (∑ v ∈ P, bareContacts G (H \ P) v) ≤ F.card := by
  intro P F
  have hPH : P ⊆ H := filter_subset _ _
  have hRows : (P : Set (Fin 67)).PairwiseDisjoint (exclusiveLows G H) := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    exact hne.symm ((mem_filter.mp hlx).2.2 y (hPH hy) (mem_filter.mp hly).2.1)
  have hL (v : Fin 67) (hv : v ∈ P) : 4 + bareContacts G (H \ P) v ≤ (exclusiveLows G H v).card := by
    obtain ⟨hvH,hv8,hv10⟩ := mem_filter.mp hv
    obtain ⟨J,hJ,hJ12,hJ6,hKeep,hRet,hTotal,_⟩ :=
      rank_twelve_eight_ten_terminal ctx hH hAlpha hvH hv10 hv8
    obtain ⟨_,hCount,_⟩ :=
      rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hvH hJ hJ12 hJ6 hRet.ge hTotal
    have hOut := rank_twelve_eight_ten_terminal_outside_bound hKeep hJ6 hCount
    exact (Nat.add_le_add_left hOut 4).trans
      (rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha hvH hJ hJ12 hJ6 hRet.ge)
  have hUp := sum_le_sum hL
  change 4 * P.card + (∑ v ∈ P, bareContacts G (H \ P) v) ≤ (P.biUnion (exclusiveLows G H)).card
  rw [card_biUnion hRows]
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm P.card 4] at hUp
  exact hUp

open Classical in
theorem rank_twelve_eight_ten_family_coverage
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ6 : (J ∩ H).card = 6) :
    let P := eightTenHighs G H
    let F := P.biUnion (exclusiveLows G H)
    F.card ≤ 33 + 2 * (J ∩ P).card := by
  intro P F
  have hPH : P ⊆ H := filter_subset _ _
  have hExclusive (l : Fin 67) (hl : l ∈ F) : ∃ v ∈ P, Bare G v l ∧ ∀ q ∈ H, q ≠ v → ¬ Bare G q l := by
    obtain ⟨v,hv,hlv⟩ := mem_biUnion.mp hl
    obtain ⟨_,hBare,hUnique⟩ := mem_filter.mp hlv
    exact ⟨v,hv,hBare,fun q hq hne hb => hne (hUnique q hq hb)⟩
  have hFH : Disjoint F H := disjoint_left.mpr fun l hl hH => by
    obtain ⟨v,_,hlv⟩ := mem_biUnion.mp hl
    exact (mem_sdiff.mp (mem_filter.mp hlv).1).2 hH
  have h := exclusive_lows_coverage_of_independent_twelve ctx.fourFree ctx.no14 hJ hJ12 hPH hFH
    (fun l hl => ctx.lowGrade l (mem_sdiff.mp hl).2) hExclusive
  have hc := (card_sdiff_add_card_inter J H).trans hJ12
  omega

#print axioms rank_twelve_eight_ten_family_supply
#print axioms rank_twelve_eight_ten_family_coverage
end Erdos151.Order67
