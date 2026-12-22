import Order67G11TransferCheap

/-! Average the additional loss above one over the live vertices
with five bare neighbours. -/
namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

private def bump (b : Nat) : Nat := if 12 ≤ b then 2 else if 11 ≤ b then 1 else 0

theorem average (h4 : G.CliqueFree 4)
    (cap : ∀ U, Erdos151.Order67.Safe G U → U.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (ne : (live G univ).Nonempty)
    {a : Nat} (pos : 0 < a) (small : poolShortfall G + a ≤ 21) :
    ∃ x ∈ live G univ, bareDegree G x = 5 ∧ ∃ u : Nat,
      a*u ≤ 10*(Band.heavySet G).card ∧
      (∑ y ∈ (highSet G).filter (Bare G x), debit (bareDegree G y)) ≤ 5 + 2*u := by
  let F := (live G univ).filter (fun x => bareDegree G x = 5)
  have many : a ≤ F.card := by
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
  let cost (x) := ∑ y ∈ (highSet G).filter (Bare G x), bump (bareDegree G y)
  obtain ⟨x,hx,best⟩ := exists_min_image F cost (card_pos.mp (pos.trans_le many))
  have low := sum_le_sum best
  rw [sum_const,smul_eq_mul] at low
  have flip : (∑ x ∈ F, ∑ y ∈ (highSet G).filter (Bare G x), bump (bareDegree G y)) =
      ∑ y ∈ highSet G, (F.filter (Bare G y)).card * bump (bareDegree G y) := by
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
  unfold cost at low
  rw [flip] at low
  have upper := sum_le_sum (s:=highSet G) fun y _ => show
      (F.filter (Bare G y)).card * bump (bareDegree G y) ≤ if 11 ≤ bareDegree G y then 10 else 0 by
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
    unfold bump
    split_ifs <;> omega
  have eq : (highSet G).filter (fun y => 11 ≤ bareDegree G y) = Band.heavySet G := by
    ext z
    simp [highSet,Band.heavySet]
    omega
  rw [← sum_filter,eq,sum_const,smul_eq_mul] at upper

  obtain ⟨mem,five⟩ := mem_filter.mp hx
  refine ⟨x,mem,five,cost x,?_ ,?_⟩
  · rw [mul_comm 10]
    exact (Nat.mul_le_mul_right _ many).trans (low.trans upper)
  let T := (highSet G).filter (Bare G x)
  have cnt : T.card ≤ 5 := by
    rw [← five]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have eq := sum_le_sum (s:=T) (fun y _ => show
      debit (bareDegree G y) ≤ 1 + 2*bump (bareDegree G y) by
    unfold debit bump
    split_ifs <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum] at eq
  exact eq.trans (Nat.add_le_add_right cnt _)

#print axioms average
end Erdos151.Order67.G11.Frontier.Transfer
