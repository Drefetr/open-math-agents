namespace Erdos151.Order67.G11.Frontier.Transfer.Fork
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core Third Pair
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

set_option maxRecDepth 32000 in
private theorem terminal11 (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (h3 : IncludesThree G)
    (hc : Erdos151.Order67.highCount G = 26)
    (x12 : (Band.heavySet G).card ≤ 12) (tiny : poolExcess G ≤ 15)
    {x : Fin 67} (lx : x ∈ live G univ) (tax : Fin 67 → Nat)
    (le : ∀ v ∈ highSet G, cost G x v ≤ tax v ∨
      charge (G.degree v) (bareDegree G v) ≤ tax v) :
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
      rcases le v.val (mem_filter.mpr ⟨mem_univ _,by omega⟩) with l|l
      · exact p.trans (Nat.add_le_add (Nat.add_le_add le_rfl l) le_rfl)
      · exact l.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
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


def debit (d b : Nat) : Nat :=
  if 12 ≤ b then 5 else if 11 ≤ b ∨ (b = 10 ∧ 10 < d) then 3 else if b = 10 then 1 else 0

theorem at_five (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (h3 : IncludesThree G)
    (hc : Erdos151.Order67.highCount G = 26)
    (x12 : (Band.heavySet G).card ≤ 12) (tiny : poolExcess G ≤ 15)
    {x : Fin 67} (hx : x ∈ five G) :
    3*1284 ≤ Flow.afterLeaves X ∧
    3*(8*1284 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤
      8*Flow.afterLeaves X + 3*(124 + max 9
        (∑ v ∈ univ.filter (Bare G x), debit (G.degree v) (bareDegree G v))) := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  obtain ⟨lx,bx⟩ := mem_filter.mp hx
  let tax := fun v => if Bare G x v then debit (G.degree v) (bareDegree G v) else 0
  have le (v) (hi : v ∈ highSet G) :
      cost G x v ≤ tax v ∨ charge (G.degree v) (bareDegree G v) ≤ tax v := by
    by_cases nb : Bare G x v
    · simp only [tax,if_pos nb,cost,rich,nb,true_and,debit]
      by_cases hi12 : 12 ≤ bareDegree G v
      · left; split_ifs <;> omega
      by_cases hi11 : 11 ≤ bareDegree G v ∨ (bareDegree G v = 10 ∧ 10 < G.degree v)
      · left; split_ifs <;> omega
      right
      have small : ∀ j : Fin 11, Shape.square.weight j.val =
          (if j.val = 10 then 1 else 0) := by decide +kernel
      have e := small ⟨bareDegree G v,by omega⟩
      simp only at e
      unfold charge
      rw [e]
      split_ifs <;> omega
    left
    simp only [cost,rich,nb,false_and,if_false,add_zero]
    split
    · next h => exact (h.2 (all_live hd hx (mem_filter.mpr ⟨mem_univ _,h.1,nb⟩))).elim
    exact Nat.zero_le _
  have p := terminal11 h4 cap X h3 hc x12 tiny lx tax le
  simp only [bx,Nat.sub_self,mul_zero,add_zero,tax,← sum_filter] at p
  exact p

#print axioms at_five

private theorem ordinary_large11 (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (h3 : IncludesThree G)
    (hc : Erdos151.Order67.highCount G = 26)
    (x12 : (Band.heavySet G).card ≤ 12) (tiny : poolExcess G ≤ 15)
    (ne : (live G univ).Nonempty) (sm : 8 < poolShortfall G) :
    6*(8*1284 + (∑ v, psi (G.degree v) (bareDegree G v)) + 36) ≤
      16*Flow.afterLeaves X + 6*145 + 27*poolShortfall G := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  obtain ⟨x,hx,best⟩ := exists_min_image (live G univ) (fun y => 5-bareDegree G y) ne
  have price : 21*(5-bareDegree G x) ≤ poolShortfall G := by
    have sum := sum_le_sum best
    rw [sum_const,smul_eq_mul] at sum
    exact (Nat.mul_le_mul_right _ (live_minimum_eight ne).1).trans sum
  obtain ⟨fee,n⟩ := cost_bound hd hx
  have t := (terminal11 h4 cap X h3 hc (by omega) tiny hx (cost G x) (fun _ _ => .inl le_rfl)).2
  have bound : 0 < 5-bareDegree G x → 21 ≤ poolShortfall G := by omega
  by_cases full : bareDegree G x = 5
  · omega
  have := live_low hd hx
  omega

theorem ordinary_no_five (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (h3 : IncludesThree G)
    (hc : Erdos151.Order67.highCount G = 26)
    (x12 : (Band.heavySet G).card ≤ 12) (tiny : poolExcess G ≤ 15)
    (ne : (live G univ).Nonempty) (empty : (five G).card = 0) :
    6*(8*1284 + (∑ v, psi (G.degree v) (bareDegree G v)) + 36) ≤
      16*Flow.afterLeaves X + 6*145 + 27*poolShortfall G := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  have cost := sum_le_sum (s:=live G univ) (fun v hv => show 1 ≤ 5-bareDegree G v by
    have low := live_low hd hv
    have diff : bareDegree G v ≠ 5 := by
      intro b
      exact (not_lt_of_ge empty.le) (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,b⟩⟩)
    omega)
  rw [sum_const,smul_eq_mul,mul_one] at cost
  apply ordinary_large11 h4 cap X h3 hc x12 tiny ne
  exact lt_of_lt_of_le (by decide : 8 < 21) ((live_minimum_eight ne).1.trans cost)

#print axioms ordinary_no_five

end Erdos151.Order67.G11.Frontier.Transfer.Fork
