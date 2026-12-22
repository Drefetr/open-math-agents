import Order67G11ForkCheap
import Order67G11ThirdColour

namespace Erdos151.Order67.G11.Frontier.Transfer.Fork
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core Third Pair
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem all_live (hd : ∀ z, G.degree z ≤ 13) {x} (hx : x ∈ five G) :
    markedNbrs G x ⊆ live G univ := by
  obtain ⟨lx,b⟩ := mem_filter.mp hx
  have marked := TwentyFive.live_marked G x lx
  have eq : markedNbrs G x ∩ live G univ = markedNbrs G x :=
    eq_of_subset_of_card_le inter_subset_left (by
      have := original_partition G x
      have := hd x
      omega)
  exact inter_eq_left.mp eq

set_option maxRecDepth 32000 in
private theorem terminal (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (h3 : IncludesThree G)
    (hc : Erdos151.Order67.highCount G = 26)
    (x10 : (Band.heavySet G).card ≤ 10) (tiny : poolExcess G ≤ 15)
    {x : Fin 67} (lx : x ∈ live G univ) (tax : Fin 67 → Nat)
    (le : ∀ v ∈ highSet G, cost G x v ≤ tax v) :
    3*1284 ≤ Flow.afterLeaves X + 12*(5-bareDegree G x) ∧
    3*(8*1284 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤
      8*Flow.afterLeaves X + 3*(124 + max 9 (∑ v, tax v)) + 96*(5-bareDegree G x) := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  let R := (univ : Finset (Fin 67)).erase x
  have keep : highSet G ⊆ R := Surge.high_kept hd (subset_univ _) lx
  have sub : quiet G ⊆ R := Surge.quiet_kept (subset_univ _) lx
  have done : live G R = ∅ := by
    by_contra! bad
    have low := (live_minimum_eight bad).2
    have drop := live_drop_eight h4 lx
    have := excess_le_pool G
    dsimp only at drop
    unfold R at low
    split at drop <;> omega
  obtain ⟨E,δ,fit,cut,paid⟩ := Third.comparison G R keep (Surge.bare_bound hd) cap sub
    (good_of_live_empty h4 done) tax (by
      intro c P b sym v
      by_cases low : bareDegree G v.val ≤ 5
      · have z : charge (G.degree v.val) (bareDegree G v.val) = 0 := by
          simp [charge,Shape.weight,show bareDegree G v.val - 9 = 0 by omega,
            show bareDegree G v.val ≠ 10 by omega]
        rw [z]
        exact Nat.zero_le _
      have p := price_at h3 hd x rfl P b sym v
      have l := le v.val (mem_filter.mpr ⟨mem_univ _,by omega⟩)
      exact p.trans (Nat.add_le_add (Nat.add_le_add le_rfl l) le_rfl))
  have cnt : Rᶜ.card = 1 := by simp [R]
  have low : 312 ≤ E := Surge.minimum cnt (by decide) (by decide) fit
  have width : 3*(36+4*E) + δ ≤ Flow.afterLeaves X + 12*(5-bareDegree G x) := by
    have step := Tide.price_step lx (subset_univ _)
    have init := leafWidth_univ G X
    have rb : residualBare G univ x = bareDegree G x := rfl
    rw [rb] at step
    unfold Flow.afterLeaves
    unfold R at paid
    omega
  rw [show R.card = 66 from Surge.order_eq cnt] at cut
  have := psi_upper hc
  by_cases small : E ≤ 316
  · have bound : squareLimit 66 E ≤ 57+32*(E-312) := by
      interval_cases E <;> decide +kernel
    omega
  omega

theorem book_rich (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (h3 : IncludesThree G)
    (hc : Erdos151.Order67.highCount G = 26)
    (x10 : (Band.heavySet G).card ≤ 10) (tiny : poolExcess G ≤ 15)
    (ne : (hits G).Nonempty) :
    3*1284 ≤ Flow.afterLeaves X ∧
    3*(8*1284 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤
      8*Flow.afterLeaves X + 3*(if 5*(richSet G).card < 3*(hits G).card then 137 else 139) := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  obtain ⟨x,hx,fee⟩ := cheap_rich h4 cap X ne
  obtain ⟨lx,bx⟩ := mem_filter.mp hx
  have le (v) (hi : v ∈ highSet G) : cost G x v ≤ pay G x v := by
    unfold cost pay
    apply Nat.add_le_add_right
    split
    · next h =>
      have bare : Bare G x v := by
        by_contra miss
        exact h.2 (all_live hd hx (mem_filter.mpr ⟨mem_univ _,h.1,miss⟩))
      rw [if_pos ⟨hi,bare⟩]
    exact Nat.zero_le _
  obtain ⟨lo,extra⟩ := terminal h4 cap X h3 hc x10 tiny lx _ le
  split <;> split at fee <;> omega

theorem ordinary_ten (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (h3 : IncludesThree G)
    (hc : Erdos151.Order67.highCount G = 26)
    (x10 : (Band.heavySet G).card ≤ 10) (tiny : poolExcess G ≤ 15)
    (ne : (live G univ).Nonempty) :
    6*(8*1284 + (∑ v, psi (G.degree v) (bareDegree G v)) + 36) ≤
      16*Flow.afterLeaves X + 6*145 + 27*poolShortfall G := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  have lo := (Surge.small_excess ne).1
  have debt := (pool_caps G hd ne).2.2.1
  by_cases sm : poolShortfall G ≤ 8
  · have many : 13 ≤ (five G).card := by
      have point := sum_le_sum (s:=live G univ) (fun x hx => show
        1 ≤ (5-bareDegree G x) + (if bareDegree G x = 5 then 1 else 0) by
          have := live_low hd hx
          split <;> omega)
      rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,mul_one] at point
      have := (live_minimum_eight ne).1
      unfold poolShortfall at sm
      unfold five
      omega
    obtain ⟨x,hx,n⟩ := pick_rich h4 cap X (five G) Subset.rfl (card_pos.mp (by omega))
    have hev := rich_le G
    have m := (Nat.mul_le_mul_right _ many).trans n
    obtain ⟨lx,bx⟩ := mem_filter.mp hx
    have fee := (cost_bound hd lx).1
    have t := (terminal h4 cap X h3 hc x10 tiny lx (cost G x) (fun _ _ => le_rfl)).2
    omega
  obtain ⟨x,hx,best⟩ := exists_min_image (live G univ) (fun y => 5-bareDegree G y) ne
  have price : 21*(5-bareDegree G x) ≤ poolShortfall G := by
    have sum := sum_le_sum best
    rw [sum_const,smul_eq_mul] at sum
    exact (Nat.mul_le_mul_right _ (live_minimum_eight ne).1).trans sum
  obtain ⟨fee,n⟩ := cost_bound hd hx
  have t := (terminal h4 cap X h3 hc x10 tiny hx (cost G x) (fun _ _ => le_rfl)).2
  have bound : 0 < 5-bareDegree G x → 21 ≤ poolShortfall G := by omega
  by_cases full : bareDegree G x = 5
  · omega
  have := live_low hd hx
  omega

theorem book (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (h3 : IncludesThree G)
    (hc : Erdos151.Order67.highCount G = 26)
    (x9 : (Band.heavySet G).card ≤ 9) (tiny : poolExcess G ≤ 15)
    (ne : (hits G).Nonempty) :
    3*1284 ≤ Flow.afterLeaves X ∧
    3*(8*1284 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤
      8*Flow.afterLeaves X + 3*(if 5*(Band.heavySet G).card < 3*(hits G).card then 137 else 139) := by
  have p := book_rich h4 cap X h3 hc (by omega) tiny ne
  have := rich_le G
  split <;> split at p <;> omega

theorem ordinary (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (h3 : IncludesThree G)
    (hc : Erdos151.Order67.highCount G = 26)
    (x9 : (Band.heavySet G).card ≤ 9) (tiny : poolExcess G ≤ 15)
    (ne : (live G univ).Nonempty) :
    6*(8*1284 + (∑ v, psi (G.degree v) (bareDegree G v)) + 36) ≤
      16*Flow.afterLeaves X + 6*145 + 27*poolShortfall G :=
  ordinary_ten h4 cap X h3 hc (by omega) tiny ne

#print axioms book_rich
#print axioms ordinary_ten
#print axioms ordinary
#print axioms book
end Erdos151.Order67.G11.Frontier.Transfer.Fork