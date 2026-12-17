import Order67G11ElevenForkExtra
import Order67G11Five
import Order67G11TwentyFourDense
import Order67G11ForkBook

/-! Consequences of the five-hub exclusion for low-excess live pools.
The case of a full-bare live vertex uses the actual loss of the square
weight at its bare neighbours. -/
namespace Erdos151.Order67.G11.Frontier.Transfer.Lamp
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

open Fork Third

theorem more (ne : (live G univ).Nonempty) :
    48 ≤ (live G univ).card + 2*poolExcess G + 2*(densePool G univ).card := by
  have t := (live_minimum_eight ne).1
  have e := (Surge.small_excess ne).1
  have dense := live_dense_eight G univ
  have cost := excess_le_pool G
  by_contra! bad
  have tiny : poolExcess G ≤ 9 := by omega
  have d := dense_five ne tiny
  obtain ⟨v,hv⟩ := ne
  obtain ⟨Q,c,sub,_⟩ := mem_live.mp hv
  have av := c.live sub
  have count : Six.hubs Q ⊆ densePool G univ := by
    apply Subset.trans _ (LiveEight.heavy_sub G univ)
    intro x hx
    obtain ⟨a,z⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨av a,z.trans (c.degree_inside av x)⟩
  have step : 2*Q.edgeFinset.card ≤ 8*(active Q).card + liveExcess G univ := by
    rw [← sum_degree_active]
    have eq : (∑ x ∈ active Q, Q.degree x) = ∑ x ∈ active Q, (8 + (Q.degree x - 8)) :=
      sum_congr rfl fun x hx => (Nat.add_sub_of_le (c.positive x hx)).symm
    rw [eq,sum_add_distrib,sum_const,smul_eq_mul,mul_comm]
    exact Nat.add_le_add_left ((sum_le_sum fun x _ =>
      Nat.sub_le_sub_right (c.degree_inside av x) 8).trans (sum_le_sum_of_subset av)) _
  have t1 := c.twenty_one
  have t2 := card_le_card av
  have e1 := c.excess_eight
  have q : (Six.hubs Q).card = 5 := by
    have hi := card_le_card count
    by_contra! o
    have := Dense.four_hubs c (by omega)
    omega
  exact Eight.no_five c (by omega) (by omega) q

private theorem hit {x} (hx : x ∈ hits G) :
    (∑ v ∈ univ.filter (Bare G x), Fork.debit (G.degree v) (bareDegree G v)) ≤
      9 + 2*(univ.filter (rich G x)).card ∧ (univ.filter (rich G x)).card ≤ 3 := by
  have three := (mem_filter.mp hx).2
  have sub : univ.filter (rich G x) ⊆ (highSet G).filter (Bare G x) := by
    intro y hy
    obtain ⟨_,b,r⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,b⟩
  have bill := sum_le_sum (s:=univ.filter (Bare G x)) (fun v hv => show
      Fork.debit (G.degree v) (bareDegree G v) ≤
        (if v ∈ highSet G then 3 else 0) + (if 12 ≤ bareDegree G v then 2 else 0) by
    have hh : v ∈ highSet G ↔ 6 ≤ bareDegree G v := by simp [highSet]
    simp only [hh,Fork.debit]
    split_ifs <;> omega)
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    show (univ.filter (Bare G x)).filter (· ∈ highSet G) = (highSet G).filter (Bare G x) by
      ext; simp [and_comm],
    show (univ.filter (Bare G x)).filter (fun v => 12 ≤ bareDegree G v) =
      univ.filter (rich G x) by ext; simp [rich]] at bill
  change ((highSet G).filter (Bare G x)).card = 3 at three
  have := card_le_card sub
  omega

theorem width (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (h3 : IncludesThree G)
    (hc : Erdos151.Order67.highCount G = 26)
    (x12 : (Band.heavySet G).card ≤ 12)
    (ne : (live G univ).Nonempty) (tiny : poolExcess G ≤ 15) :
    let P := ∑ v, psi (G.degree v) (bareDegree G v)
    let T := poolEnergy G
    let E := poolExcess G
    let u := (densePool G univ).card
    let D := poolShortfall G
    let W := Flow.afterLeaves X
    3*308514 + 90*P ≤ 240*W + 3*(53*T+293*E+106*u) ∨
    ((∀ x ∈ hits G, 3 ≤ (univ.filter (rich G x)).card) ∧
     3*308454 + 90*P ≤ 240*W + 3*(53*T+293*E+106*u)) ∨
    (¬(hits G).Nonempty ∧ 3*304770 + 90*P ≤ 240*W + 3*135*D) := by
  dsimp only
  have p := more ne
  have e := (Surge.small_excess ne).1
  have eq := pool_add G
  by_cases yes : (hits G).Nonempty
  · by_cases all : ∀ x ∈ hits G, 3 ≤ (univ.filter (rich G x)).card
    · obtain ⟨x,hx⟩ := yes
      have w := (at_five h4 cap X h3 hc x12 tiny (mem_filter.mp hx).1).2
      have b := hit hx
      exact .inr (.inl ⟨all,by omega⟩)
    push Not at all
    obtain ⟨x,hx,cost⟩ := all
    have w := (at_five h4 cap X h3 hc x12 tiny (mem_filter.mp hx).1).2
    have b := hit hx
    left; omega
  right; right
  refine ⟨yes,?_⟩
  rcases (five G).eq_empty_or_nonempty with none | ⟨x,hx⟩
  · have := ordinary_no_five h4 cap X h3 hc x12 tiny ne (by rw [none];rfl)
    omega
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have debt := (pool_caps G hd ne).2.2.1
  have w := (at_five h4 cap X h3 hc x12 tiny hx).2
  have b := sum_le_sum (s:=univ.filter (Bare G x)) (fun v _ => show
      Fork.debit (G.degree v) (bareDegree G v) ≤ 5 by unfold Fork.debit; split_ifs <;> decide)
  rw [sum_const,smul_eq_mul,show (univ.filter (Bare G x)).card = 5 from (mem_filter.mp hx).2] at b
  omega

#print axioms more
#print axioms width
end Erdos151.Order67.G11.Frontier.Transfer.Lamp