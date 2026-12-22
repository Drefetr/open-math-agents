import Order67G11AnchorTwelve
import Order67G11BandPoint
import Order67G11LiveEight
import Order67G11LivePool

/-! An expensive live vertex of bare degree five requires at least
eleven units from the four heavy vertices. Each heavy vertex supplies
at most thirty units. -/
namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

def debit (b : Nat) : Nat := if 12 ≤ b then 5 else if 11 ≤ b then 3 else 1

private def fee (b : Nat) : Nat := if 12 ≤ b then 6 else if 11 ≤ b then 5 else 0

private theorem expensive {x : Fin 67} (bx : bareDegree G x = 5)
    (bad : 9 < ∑ y ∈ (highSet G).filter (Bare G x), debit (bareDegree G y)) :
    11 ≤ ∑ y ∈ (highSet G).filter (Bare G x), fee (bareDegree G y) := by
  let T := (highSet G).filter (Bare G x)
  have lim : T.card ≤ 5 := by
    rw [← bx]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have first := sum_le_sum (s:=T) (fun y _ => show
    debit (bareDegree G y) ≤ 1 + (if 11 ≤ bareDegree G y then 4 else 0) by
      unfold debit
      split_ifs <;> omega)
  have second := sum_le_sum (s:=T) (fun y _ => show
    debit (bareDegree G y) + (if 11 ≤ bareDegree G y then 8 else 0) ≤ 1 + 2*fee (bareDegree G y) by
      unfold debit fee
      split_ifs <;> omega)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at first
  rw [sum_add_distrib,← sum_filter,sum_add_distrib,← mul_sum,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at second
  change 9 < ∑ y ∈ T, debit (bareDegree G y) at bad
  change 11 ≤ ∑ y ∈ T, fee (bareDegree G y)
  omega

theorem cheap (h4 : G.CliqueFree 4) (cap : ∀ U, Erdos151.Order67.Safe G U → U.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (ne : (live G univ).Nonempty)
    (x4 : (Band.heavySet G).card = 4) (small : poolShortfall G ≤ 10) :
    ∃ x ∈ live G univ, bareDegree G x = 5 ∧
      (∑ y ∈ (highSet G).filter (Bare G x), debit (bareDegree G y)) ≤ 9 := by
  let F := (live G univ).filter (fun x => bareDegree G x = 5)
  have many : 11 ≤ F.card := by
    have point := sum_le_sum (s:=live G univ) (fun x hx => show
      1 ≤ (5-bareDegree G x) + (if bareDegree G x = 5 then 1 else 0) by
        have hd : G.degree x ≤ 13 := by
          simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 x)
        have b := (live_degree hx).trans (insideMarked_mono G (subset_univ _) x)
        rw [insideMarked_univ] at b
        split <;> omega)
    rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,mul_one] at point
    have := (live_minimum_eight ne).1
    unfold poolShortfall at small
    unfold F
    omega
  by_contra! bad
  have low := sum_le_sum (s:=F) (fun x hx =>
    expensive (mem_filter.mp hx).2 (bad x (mem_filter.mp hx).1 (mem_filter.mp hx).2))
  rw [sum_const,smul_eq_mul] at low
  have flip : (∑ x ∈ F, ∑ y ∈ (highSet G).filter (Bare G x), fee (bareDegree G y)) =
      ∑ y ∈ highSet G, (F.filter (Bare G y)).card * fee (bareDegree G y) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_filter,sum_const,smul_eq_mul]
    have e : F.filter (fun x => Bare G x y) = F.filter (Bare G y) := by
      ext z
      simp only [mem_filter]
      exact and_congr_right fun _ => ⟨low_bare_flip G,low_bare_flip G⟩
    rw [e]
  rw [flip] at low
  have upper := sum_le_sum (s:=highSet G) fun y _ => show
      (F.filter (Bare G y)).card * fee (bareDegree G y) ≤ if 11 ≤ bareDegree G y then 30 else 0 by
    have bound : (F.filter (Bare G y)).card ≤ bareDegree G y - highBareContacts G y := by
      rw [show bareDegree G y - highBareContacts G y =
        ((univ.filter (Bare G y)) \ ((highSet G).filter (Bare G y))).card from
          (card_sdiff_of_subset (filter_subset_filter _ (subset_univ _))).symm]
      apply card_le_card
      intro x hx
      obtain ⟨xf,b⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,fun h => ?_⟩
      have := (mem_filter.mp (mem_filter.mp h).1).2
      have := (mem_filter.mp xf).2
      omega
    have one := (retained_anchor_limits h4 cap (X y)).1
    have two := anchor_twelve_limit h4 cap (X y)
    unfold fee
    split_ifs <;> omega
  have eq : (highSet G).filter (fun y => 11 ≤ bareDegree G y) = Band.heavySet G := by
    ext z
    simp [highSet,Band.heavySet]
    omega
  rw [← sum_filter,eq,sum_const,smul_eq_mul,x4] at upper
  omega

#print axioms cheap
end Erdos151.Order67.G11.Frontier.Transfer
