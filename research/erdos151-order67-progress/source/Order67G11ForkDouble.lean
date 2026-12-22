import Order67G11ForkStep

namespace Erdos151.Order67.G11.Frontier.Transfer.Fork
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem double (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (small : (live G univ).card ≤ 31)
    (mid : poolExcess G ≤ 29)
    (many : 4*(densePool G univ).card + poolExcess G < 8*(five G).card)
    (enough : 13 ≤ (five G).card ∨ 4*(live G univ).card + poolExcess G < 12*(five G).card) :
    3*1284 ≤ Flow.afterLeaves X ∨
    (22 ≤ poolExcess G ∧ 3*1268 ≤ Flow.afterLeaves X) := by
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
  obtain ⟨big,y,hy,by5,endY⟩ := step h4 cap X small mid hx loss enough (nonempty_iff_ne_empty.mpr done)
  refine .inr ⟨big,?_⟩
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

#print axioms double
end Erdos151.Order67.G11.Frontier.Transfer.Fork
