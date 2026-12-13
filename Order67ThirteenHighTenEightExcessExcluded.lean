import Order67ThirteenHighTenEightExcessProbe
import Order67ThirteenHighTenEightNeighbourSaturation

/-! Simultaneous charges at a two-contact terminal eliminate high excess twelve. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_original_eight_neighbour_grades_le_twenty_six {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      (∑ y∈H.filter (Bare G x),(bareDegree G y-5))≤26 := by
  intro H x hx10 hx8
  let P := H.filter (Bare G x)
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
  let u (z : Fin 67) := 2*b z+l z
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
  have hRow (y : Fin 67) (hy : y ∈ P) : 2*u y ≤ 26+d y := eight_neighbour_row_score ctx hH ha
    (fun _ hz => (mem_filter.mp hz).2) (mem_filter.mp hy).1 (hd1 y hy)

  have hBudget := (rank_ten_original_eight_neighbours_grade_budget hG hc hn ha x hx10 hx8).1
  change (∑ y∈P,b y)≤27 at hBudget
  change (∑ y∈P,b y)≤26
  by_contra! hbig
  have hB : (∑ y∈P,b y)=27 := by omega
  have hHigh (v : Fin 67) (hv : v∈H) : 6≤bareDegree G v := (mem_filter.mp hv).2
  have h0 := (eight_high_neighbourhood_weights ctx hH ha hHigh hx10 hx8 0
    (fun y => 0*b y+G.degree y) (fun y => 0*b y+l y)
    (fun _ _ => Nat.le_add_right _ _) (fun _ _ => by dsimp [b,l]; omega)).2.2
  change 0*(_ : Nat)+60≤∑ y∈P,(0*b y+l y) at h0
  simp only [Nat.zero_mul,Nat.zero_add] at h0
  have hL : 60≤∑ y∈P,l y := h0
  have hU : 228≤∑ y∈P,2*u y := by
    dsimp only [u]
    rw [←mul_sum,sum_add_distrib,←mul_sum,hB]
    omega
  have hOdd (y : Fin 67) (hy : y∈P) : (d y=3 → 2*u y≤26) ∧ (d y=5 → 2*u y≤28) := by
    have hyH := (mem_filter.mp hy).1
    have hg : 6≤bareDegree G y := (mem_filter.mp hyH).2
    obtain ⟨_,hb,ht,_,hLo⟩ := initial_high_caps ctx hH ha hyH
    have hp : purity G y≤1 := by unfold purity; split <;> decide
    dsimp only [d,u,b,l]
    constructor
    · intro h3
      have hbound := thin_high_low_score ctx ha hg (ht (by omega)) (by omega : bareContacts G H y≤3)
        (fun hh => grade_nine_pure_of_at_most_three_high_bare_contacts ctx ha
          (fun z hz => (by decide : 5≤6).trans (mem_filter.mp hz).2) hh (by omega))
      omega
    · intro h5
      split_ifs at hLo <;> omega
  have hD := (rank_ten_original_eight_neighbours_contact_bound hG hc hn ha x hx10 hx8).2.1
  change (∑ y∈P,d y)≤22 at hD
  obtain ⟨hCases,hScore,hI,hK,hCol⟩ := eight_row_slack_ledger d u hPc
    (fun y hy => ⟨hd1 y hy,hd5 y hy⟩) hRow hOdd hU hD
  refine eight_row_grade_ledger_impossible d (bareDegree G) hPc hB hCases ?_ hI hK hCol ?_
  · intro y hy
    obtain ⟨_,hb,h9,_,_⟩ := initial_high_caps ctx hH ha (mem_filter.mp hy).1
    dsimp only [d]
    constructor <;> intro h <;> first | omega | exact h9 (by omega)
  · intro y hy h2 h8
    have h2' : bareContacts G H y=2 := h2
    obtain ⟨_,_,h9,_,_⟩ := initial_high_caps ctx hH ha (mem_filter.mp hy).1
    have hs := hScore y hy
    change 26+bareContacts G H y≤2*(2*(bareDegree G y-5)+(ordinaryContacts G (lows H) y-purity G y))+2 at hs
    rw [h2'] at hs
    exact eight_excess_two_contact_probe ctx hH ha hxH hx8 hy h2' h8 (h9 (by omega)) hs

theorem rank_ten_original_eight_neighbours_high_excess_le_eleven {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      bareHighExcess G H (bareRow G x)≤11 := by
  intro H x hx10 hx8
  have hb := rank_ten_original_eight_neighbour_grades_le_twenty_six hG hc hn ha x hx10 hx8
  change (∑ y∈H.filter (Bare G x),(bareDegree G y-5))≤26 at hb
  have hE0 := (rank_ten_original_eight_neighbours_contact_bound hG hc hn ha x hx10 hx8).1
  change bareHighExcess G H (bareRow G x)≤12 at hE0
  by_contra! hge
  have he : bareHighExcess G H (bareRow G x)=12 := by omega
  have hh := ((rank_ten_original_eight_neighbours_grade_budget hG hc hn ha x hx10 hx8).2 he).1
  change (∑ y∈H.filter (Bare G x),(bareDegree G y-5))=27 at hh
  omega

#print axioms rank_ten_original_eight_neighbour_grades_le_twenty_six
#print axioms rank_ten_original_eight_neighbours_high_excess_le_eleven
end Erdos151.Order67.RankTenJoint
