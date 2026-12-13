import Order67ThirteenHighTenNineNeighbourWeightOne
import Order67ThirteenHighTenNineNonindependentComplement
import Order67ThirteenHighTenNineComplementScores
import Order67ThirteenHighTenNineNeighbourScores

/-! The four highs outside a nine-neighbour grade-ten row must be ordinarily independent. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical

theorem rank_ten_original_nine_neighbours_complement_independent {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun j => 6 ≤ bareDegree G j
    ∀ x, bareDegree G x = 10 → bareContacts G H x = 9 →
      G.IsIndepSet ((H \ H.filter (Bare G x) : Finset (Fin 67)) : Set (Fin 67)) := by
  intro H x hx10 hx9
  by_contra hEdge
  let P := H.filter (Bare G x)
  let a := bareContacts G H
  let b (y : Fin 67) := bareDegree G y-5
  let l (y : Fin 67) := ordinaryContacts G (lows H) y-purity G y
  let s1 (y : Fin 67) := b y + l y
  let s2 (y : Fin 67) := 2*b y + l y
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! ht
    exact hv (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have hHigh (y : Fin 67) (hy : y ∈ H) : 6 ≤ bareDegree G y := (mem_filter.mp hy).2
  obtain ⟨hxH,hPc,_,_,_,_,_,_,_,_,hRows⟩ := next_high_contact_root_row_profile ctx hH ha hHigh hx10 hx9
  change P.card = 9 at hPc
  have h3 := (rank_ten_original_nine_neighbours_nonindependent_complement hG hc hn ha x hx10 hx9 hEdge).1
  have hSum (y : Fin 67) (hy : y ∈ P) : s1 y + s2 y ≤ 23 + (if 3 ≤ a y then 1 else 0) := by
    have hyH := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2
    have hp : Bare G y x := ⟨hxy.1.symm,fun ⟨w,h₁,h₂⟩ => hxy.2 ⟨w,h₂,h₁⟩⟩
    have hPos : 1 ≤ a y := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,hp⟩⟩
    have hBound := nine_complement_double_score ctx ha (hHigh y hyH) (hRows y hy).2.2.2.2 hPos (h3 y hy)
      (fun hTwo T hT hi => nine_pivot_nonedgeless_nonbare_low_extra_budget ctx ha hyH (hHigh y hyH)
        hH hxH hp hx9 hEdge hTwo hi hT)
    change 3*b y + 2*l y ≤ 23+(if 3 ≤ a y then 1 else 0) at hBound
    dsimp only [s1,s2]
    omega
  obtain ⟨hE,hW1⟩ := nine_high_neighbourhood_weight_one ctx hH ha hHigh hx10 hx9 s1 (fun _ _ => by dsimp [s1,b,l]; omega)
  have hW2 := (nine_high_neighbourhood_weight_two ctx hH ha hHigh hx10 hx9 s2 (fun _ _ => by dsimp [s2,b,l]; omega)).2
  let E := bareHighExcess G H (ManyHigh.bareRow G x)
  change 7 ≤ E at hE
  change 14+E+74 ≤ ∑ y ∈ P,s1 y at hW1
  change 2*(14+E)+74 ≤ ∑ y ∈ P,s2 y at hW2
  have hTotal := sum_le_sum hSum
  have hLimit : (∑ y ∈ P, (23+(if 3≤a y then 1 else 0))) =
      9*23+(P.filter (fun y => 3≤a y)).card := by
    rw [sum_add_distrib,← sum_filter]
    simp [hPc]
  rw [hLimit,sum_add_distrib] at hTotal
  have hCount := rank_ten_original_nine_neighbours_contact_counts hG hc hn ha x hx10 hx9
  change (P.filter (fun y => a y=2)).card+4*(P.filter (fun y => 3≤a y)).card ≤ 13 at hCount
  omega

#print axioms rank_ten_original_nine_neighbours_complement_independent
end Erdos151.Order67.RankTenJoint
