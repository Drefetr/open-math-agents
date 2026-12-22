import Order67G11LampCold
import Order67G11ForkMiddle

namespace Erdos151.Order67.G11.Frontier.Transfer.Lamp
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

open Fork
private theorem close (h4 : G.CliqueFree 4) {R : Finset (Fin 67)} {y}
    (hy : y ∈ live G R) (small : liveExcess G R ≤ 15) : live G (R.erase y) = ∅ := by
  by_contra! bad
  have low := (live_minimum_eight bad).2
  have drop := live_drop_eight h4 hy
  dsimp only at drop
  split at drop <;> omega


private theorem step (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (tall : 31 ≤ (live G univ).card) (small : (live G univ).card ≤ 41)
    (mid : poolExcess G ≤ 27)
    {x : Fin 67} (hx : x ∈ five G)
    (loss : 2 ≤ (live G univ \ live G (univ.erase x)).card)
    (still : (live G (univ.erase x)).Nonempty) :
    20 ≤ poolExcess G ∧ ((live G univ).card ≤ (five G).card + 20 →
    ∃ y ∈ live G (univ.erase x), residualBare G (univ.erase x) y = 5 ∧
      live G ((univ.erase x).erase y) = ∅) := by
  obtain ⟨liveX,b⟩ := mem_filter.mp hx
  let R := (univ : Finset (Fin 67)).erase x
  let c := (live G univ \ live G R).card
  have eq : c = (live G univ).card - (live G R).card :=
    card_sdiff_of_subset (live_mono G (erase_subset x univ))
  obtain ⟨num,pos⟩ := live_minimum_eight still
  change 2 ≤ c at loss
  change 21 ≤ (live G R).card at num
  have smallc : c < 21 := by omega
  have paid : liveExcess G R + 12 ≤ poolExcess G := by
    refine le_trans ?_ (excess_le_pool G)
    by_cases big : 11 ≤ c
    · exact large_drop R big smallc
    have p := short_drop c _ _ _ loss (by omega) (live_drop_eight h4 liveX)
    exact le_trans (Nat.add_le_add_left (by decide : 12 ≤ 14) _) p
  change 8 ≤ liveExcess G R at pos
  refine ⟨by omega,?_⟩
  intro enough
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
    let L := five G \ B
    have inc : L ⊆ live G univ \ live G R := by
      intro i hi
      obtain ⟨fi,nb⟩ := mem_sdiff.mp hi
      exact (mem_union.mp (sub fi)).resolve_right nb
    have n : (five G).card ≤ L.card + B.card := by
      have := card_sdiff_add_card_inter (five G) B
      have := card_le_card (show five G ∩ B ⊆ B from inter_subset_right)
      unfold L; omega
    have light (i) (hi : i ∈ L) : insideMarked G (live G univ) i ≤ 8 := by
      have m := insideMarked_mono G (subset_univ (live G univ)) i
      rw [insideMarked_univ] at m
      have hd : G.degree i ≤ 13 := by
        simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 i)
      have := (mem_filter.mp (mem_sdiff.mp hi).1).2
      omega
    have z := spent R L inc light (by omega)
    have cut := (LiveEight.exact_loss (G:=G) (subset_univ R)).trans_le ((excess_le_pool G).trans mid)
    have even := liveExcess_add G univ
    rw [insideMarked_twice] at even
    have cost := LiveEight.exact_loss (G:=G) (subset_univ R)
    unfold c at *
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

theorem late (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (tall : 31 ≤ (live G univ).card) (small : (live G univ).card ≤ 41)
    (mid : poolExcess G ≤ 27)
    (many : 4*(densePool G univ).card + poolExcess G < 8*(five G).card)
    : 3*1284 ≤ Flow.afterLeaves X ∨
      (20 ≤ poolExcess G ∧ ((densePool G univ).card + poolShortfall G ≤ 20 + poolExcess G →
       3*1268 ≤ Flow.afterLeaves X)) := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  obtain ⟨x,hx,loss⟩ := force hd many
  obtain ⟨lx,bx⟩ := mem_filter.mp hx
  let R := (univ : Finset (Fin 67)).erase x
  have keep : highSet G ⊆ R := Surge.high_kept hd (subset_univ _) lx
  have sub : quiet G ⊆ R := Surge.quiet_kept (subset_univ _) lx
  have price := Tide.price_step lx (subset_univ _)
  have init := leafWidth_univ G X
  have rb : residualBare G univ x = 5 := bx
  rw [rb] at price
  have count : Rᶜ.card = 1 := by simp [R]
  by_cases done : live G R = ∅
  · obtain ⟨e,fit,paid⟩ := Pair.leaf_fits G R keep (Surge.bare_bound hd) sub cap
      (good_of_live_empty h4 done)
    have lower : 312 ≤ e := Surge.minimum count (by decide) (by decide) fit
    left
    unfold Flow.afterLeaves
    unfold R at paid
    omega
  obtain ⟨larger,w⟩ := step h4 cap X tall small mid hx loss (nonempty_iff_ne_empty.mpr done)
  refine .inr ⟨larger,?_⟩
  intro enough
  have room : (live G univ).card ≤ (five G).card + 20 := by
    have := (five_live hd).2
    omega
  obtain ⟨y,hy,by5,endY⟩ := w room
  have count2 : (R.erase y)ᶜ.card = 2 := by
    have mem : y ∈ R := live_subset G R hy
    rw [card_compl,card_erase_of_mem mem,Surge.order_eq count,Fintype.card_fin]
  obtain ⟨e,fit,paid⟩ := Pair.leaf_fits G (R.erase y) (Surge.high_kept hd keep hy)
    (Surge.bare_bound hd) (Surge.quiet_kept sub hy) cap (good_of_live_empty h4 endY)
  have lower : 299 ≤ e := Surge.minimum count2 (by decide) (by decide) fit
  have price2 := Tide.price_step hy sub
  rw [by5] at price2
  unfold Flow.afterLeaves
  unfold R at paid
  omega

#print axioms late
end Erdos151.Order67.G11.Frontier.Transfer.Lamp