import Order67ThirteenHighTenExteriorPhysicalRows
import Order67ThirteenHighTenEightExcessExcluded

/-! Only the terminal histogram test remains after checking the physical rows and all three totals. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph EightExterior
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open scoped Classical

theorem eight_pivot_grades_of_exterior_terminals {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    let d := bareContacts G H
    let l := fun y => ordinaryContacts G (lows H) y-purity G y
    (∀ y∈P, ((d y=2 ∧ bareDegree G y=8 ∧ 7≤l y) ∨ (d y=1 ∧ bareDegree G y=8 ∧ l y=7) ∨
      (d y=2 ∧ bareDegree G y=9)) → hasTerminal (histogram P d) (bareDegree G y)=true) →
    (∑ y∈P,(bareDegree G y-5))≤25 ∧ bareHighExcess G H (bareRow G x)≤10 := by
  intro H x hx10 hx8 P d l terminal
  let J := bareRow G x
  let E := bareHighExcess G H J
  let b (y : Fin 67) := bareDegree G y-5
  let B := ∑ y∈P,b y
  let L := ∑ y∈P,l y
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
  have hWeight (w : Nat) : w*(15+E)+60 ≤ w*B+L := by
    have hw := (eight_high_neighbourhood_weights ctx hH ha hHigh hx10 hx8 w
      (fun y => w*b y+G.degree y) (fun y => w*b y+l y)
      (fun _ _ => Nat.le_add_right _ _) (fun _ _ => by dsimp [l,b]; omega)).2.2
    change w*(15+E)+60 ≤ ∑ y ∈ P,(w*b y+l y) at hw
    rw [sum_add_distrib,← mul_sum] at hw
    exact hw
  have hE11 : E≤11 := rank_ten_original_eight_neighbours_high_excess_le_eleven hG hc hn ha x hx10 hx8
  have hdSum : (∑ y∈P,d y)≤21 := by
    have budget : (∑ y∈P,d y)≤10+E := hOver
    exact budget.trans (by omega)
  have hd (y : Fin 67) (hy : y∈P) : 1≤d y ∧ d y≤5 := by
    have hb := (mem_filter.mp hy).2
    refine ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare hb⟩⟩,?_⟩
    change bareContacts G H y ≤ 5
    rw [←hCross y hy,←hO]
    exact card_le_card (filter_subset _ _)
  have hLowRow (y : Fin 67) (_ : y∈P) : l y≤13 := by
    have hd13 := hn _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG y)
    have sub : (lows H).filter (G.Adj y) ⊆ G.neighborFinset y :=
      fun z hz => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2
    have u := (card_le_card sub).trans hd13
    change ordinaryContacts G (lows H) y≤13 at u
    dsimp [l]
    omega
  have hL13 := sum_le_sum hLowRow
  rw [sum_const,smul_eq_mul,hPc] at hL13
  change L≤8*13 at hL13
  have w0 := hWeight 0
  have w105 := hWeight 105
  have hB : B≤25 := by
    by_contra! h26
    apply eight_grade_twenty_six_impossible P d (bareDegree G) l hPc hd hdSum
      (fun y _ => (bare_degree_le_independence_number G y).trans_eq ha) hLowRow h26 (by omega)
    intro p q hp hq y hy
    apply eight_exterior_physical_row ctx hH ha hHigh (mem_filter.mp hy).1 (hd y hy).1 (hd y hy).2
    · intro hc
      have eq : bareDegree G y=8 := by rcases hc with h|h <;> exact h.2.1
      apply hp
      rw [←eq]
      exact terminal y hy (hc.elim Or.inl (fun h => Or.inr (Or.inl h)))
    · intro h g
      apply hq
      rw [←g]
      exact terminal y hy (Or.inr (Or.inr ⟨h,g⟩))
  exact ⟨hB,by change E≤10; omega⟩

#print axioms eight_pivot_grades_of_exterior_terminals
end Erdos151.Order67.RankTenJoint
