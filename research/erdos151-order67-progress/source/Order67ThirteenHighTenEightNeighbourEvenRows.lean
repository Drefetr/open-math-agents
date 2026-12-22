import Order67ThirteenHighTenEightNeighbourSaturation

/-! The top low score forces five high neighbours of degree two and three of degree four. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_original_eight_neighbours_top_low_score {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      let P := H.filter (Bare G x)
      bareHighExcess G H (bareRow G x)=12 →
      (∑ y ∈ P,(ordinaryContacts G (lows H) y - purity G y))=61 →
      (∑ y ∈ P,bareContacts G H y)=22 ∧
      (∀ y ∈ P, bareContacts G H y=2 ∨ bareContacts G H y=4) ∧
      (P.filter fun y => bareContacts G H y=4).card=3 ∧
      (P.filter fun y => bareContacts G H y=2).card=5 := by
  intro H x hx10 hx8 P hE hL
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
  have hd5 (y : Fin 67) (hy : y ∈ P) : d y ≤ 5 := by
    have hSub : H.filter (Bare G y) ⊆ H \ P := by
      intro z hz
      refine mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun ht => ?_⟩
      exact (mem_filter.mp hy).2.2 ⟨z,(mem_filter.mp ht).2.1.symm,(mem_filter.mp hz).2.1.symm⟩
    have hh := card_le_card hSub
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hPc] at hh
    exact hh
  have hRow (y : Fin 67) (hy : y ∈ P) : s y ≤ 26+d y := eight_neighbour_row_score ctx hH ha
    (fun _ hz => (mem_filter.mp hz).2) (mem_filter.mp hy).1 (hd1 y hy)
  have hB := ((rank_ten_original_eight_neighbours_grade_budget hG hc hn ha x hx10 hx8).2 hE).1
  change (∑ y ∈ P,b y)=27 at hB
  change (∑ y ∈ P,l y)=61 at hL
  have hs : (∑ y ∈ P,s y)=230 := by
    dsimp only [s]
    rw [← mul_sum,sum_add_distrib,← mul_sum,hB,hL]
    decide
  have ht := (rank_ten_original_eight_neighbours_contact_bound hG hc hn ha x hx10 hx8).2.1
  change (∑ y ∈ P,d y) ≤ 22 at ht
  have rhs : (∑ y ∈ P,(26+d y)) = 208+∑ y ∈ P,d y := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,hPc]
  have hTotal := sum_le_sum hRow
  rw [hs,rhs] at hTotal
  have hdTotal : (∑ y ∈ P,d y)=22 := by omega
  have hEq (y : Fin 67) (hy : y ∈ P) := (sum_eq_sum_iff_of_le hRow).mp (by rw [hs,rhs]; omega) y hy
  have hCases (y : Fin 67) (hy : y ∈ P) : d y=2 ∨ d y=4 := by
    have h1 := hd1 y hy
    have h5 := hd5 y hy
    have hEq := hEq y hy
    change 2*(2*b y+l y) = 26+d y at hEq
    omega
  have hEach (y : Fin 67) (hy : y ∈ P) : d y=2+(if d y=4 then 2 else 0) := by
    rcases hCases y hy with h|h <;> simp [h]
  have hSum := sum_congr rfl hEach
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hPc] at hSum
  change (∑ y ∈ P,d y) = 8*2+(P.filter fun y => d y=4).card*2 at hSum
  rw [hdTotal] at hSum
  have hCount : (P.filter fun y => d y=4).card=3 := by omega
  have hOther : P.filter (fun y => d y=2) = P \ P.filter (fun y => d y=4) := by
    ext y
    simp only [mem_filter,mem_sdiff]
    constructor
    · rintro ⟨hy,h2⟩
      exact ⟨hy,fun hh => (by omega : d y≠4) hh.2⟩
    · rintro ⟨hy,h4⟩
      exact ⟨hy,(hCases y hy).resolve_right (fun h => h4 ⟨hy,h⟩)⟩
  refine ⟨hdTotal,hCases,hCount,?_⟩
  change (P.filter (fun y => d y=2)).card=5
  rw [hOther,card_sdiff_of_subset (filter_subset _ _),hPc,hCount]

#print axioms rank_ten_original_eight_neighbours_top_low_score
end Erdos151.Order67.RankTenJoint
