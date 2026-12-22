import Order67G11ForkCount
import Order67G11LowPoint
import Order67G11SurgeSmall

namespace Erdos151.Order67.G11.Frontier.Transfer.Fork
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

private theorem bound (c q e E : Nat) (l : 2 ≤ c) (h : c ≤ 10)
    (drop : e + (if 21 ≤ c then 8 else max (8+q) (8*c+2*q-2*(c*c/3))) ≤ E) :
    e+14 ≤ E := by
  rw [if_neg (show ¬21 ≤ c by omega)] at drop
  interval_cases c <;> omega

private theorem close (h4 : G.CliqueFree 4) {R : Finset (Fin 67)} {y}
    (hy : y ∈ live G R) (small : liveExcess G R ≤ 15) : live G (R.erase y) = ∅ := by
  by_contra! bad
  have low := (live_minimum_eight bad).2
  have drop := live_drop_eight h4 hy
  dsimp only at drop
  split at drop <;> omega

theorem step (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (small : (live G univ).card ≤ 31)
    (mid : poolExcess G ≤ 29)
    {x : Fin 67} (hx : x ∈ five G)
    (loss : 2 ≤ (live G univ \ live G (univ.erase x)).card)
    (enough : 13 ≤ (five G).card ∨ 4*(live G univ).card + poolExcess G < 12*(five G).card)
    (still : (live G (univ.erase x)).Nonempty) :
    22 ≤ poolExcess G ∧ ∃ y ∈ live G (univ.erase x), residualBare G (univ.erase x) y = 5 ∧
      live G ((univ.erase x).erase y) = ∅ := by
  obtain ⟨liveX,b⟩ := mem_filter.mp hx
  let R := (univ : Finset (Fin 67)).erase x
  let c := (live G univ \ live G R).card
  have eq : c = (live G univ).card - (live G R).card :=
    card_sdiff_of_subset (live_mono G (erase_subset x univ))
  obtain ⟨num,pos⟩ := live_minimum_eight still
  change 2 ≤ c at loss
  change 21 ≤ (live G R).card at num
  have smallc : c ≤ 10 := by omega
  have paid : liveExcess G R + 14 ≤ poolExcess G :=
    (bound c _ _ _ loss smallc (live_drop_eight h4 liveX)).trans (excess_le_pool G)
  change 8 ≤ liveExcess G R at pos
  refine ⟨by omega,?_⟩
  have many : c+2 < (five G).card := by omega
  have h : G.degree x - bareDegree G x = 8 := by
    have m := (live_degree liveX).trans (insideMarked_mono G (subset_univ _) x)
    rw [insideMarked_univ] at m
    have hd : G.degree x ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 x)
    omega
  have three := live_eight_three h4 cap X x liveX h b
  let B := (univ.filter (Bare G x)) \ ((highSet G).filter (Bare G x))
  have low : B.card ≤ 2 := by
    have size : B.card = bareDegree G x - highBareContacts G x :=
      card_sdiff_of_subset (filter_subset_filter _ (subset_univ _))
    omega
  obtain ⟨y,fy,ny⟩ := not_subset.mp (show ¬five G ⊆ (live G univ \ live G R) ∪ B by
    intro sub
    have big : (five G).card ≤ c + B.card := (card_le_card sub).trans (card_union_le _ _)
    omega)
  obtain ⟨ly,by5⟩ := mem_filter.mp fy
  have hy : y ∈ live G R := by
    by_contra bad
    exact ny (mem_union_left _ (mem_sdiff.mpr ⟨ly,bad⟩))
  have nb : ¬Bare G y x := by
    intro b'
    refine ny (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,low_bare_flip G b'⟩,?_⟩))
    intro bad
    have := (mem_filter.mp (mem_filter.mp bad).1).2
    omega
  refine ⟨y,hy,?_,?_⟩
  · have same : (univ.erase x).filter (Bare G y) = univ.filter (Bare G y) := by
      ext z
      simp only [mem_filter,mem_erase,mem_univ,and_true,true_and]
      exact ⟨And.right, fun hz => ⟨fun e => nb (e ▸ hz),hz⟩⟩
    unfold residualBare
    rw [same]
    exact by5
  · exact close h4 hy (show liveExcess G R ≤ 15 by omega)

#print axioms step
end Erdos151.Order67.G11.Frontier.Transfer.Fork
