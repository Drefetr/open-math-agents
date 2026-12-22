import Order67G11SurgeBonus
import Order67G11TideWin

/-! Along a medium-excess path the internal excess loses at least
eight at every nonterminal step. The extra edge price can therefore
be propagated from every terminal comparison through the same rules. -/
namespace Erdos151.Order67.G11Core.Surge
open Finset SimpleGraph G11 G12 Generalisation12.Luna Tide
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} {u : Nat}
variable {B : Goal} {v : Nat}

private theorem step_drop (h4 : G.CliqueFree 4) {x : Fin 67} (hx : x ∈ live G R)
    {q : Nat} (le : q ≤ insideMarked G (live G R) x - 8) :
    liveExcess G (R.erase x) + drop (live G R \ live G (R.erase x)).card q ≤ liveExcess G R := by
  have hi := live_drop_eight h4 hx
  dsimp only at hi
  unfold drop
  split <;> split at hi <;> omega

private theorem step_legal (hd : ∀ z, G.degree z ≤ 13) (hu : (densePool G univ).card ≤ u)
    (cur : Legal u Rᶜ.card (live G R).card (liveExcess G R) (liveDebt G R))
    {S : Finset (Fin 67)} (ne : (live G S).Nonempty) (len : Sᶜ.card = Rᶜ.card + 1)
    {c q : Nat} (size : (live G S).card + c = (live G R).card) (loss : 1 ≤ c)
    (paid : liveExcess G S + drop c q ≤ liveExcess G R) :
    Legal u Sᶜ.card (live G S).card (liveExcess G S) (liveDebt G S) := by
  have le := cur.high
  have bound := cur.energy
  have eight : 8 ≤ drop c q := by unfold drop; split <;> omega
  exact eligibility hd hu ne (by omega) (by omega)

theorem bonus_follow (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hu : (densePool G univ).card ≤ u) (closed : Closed u B)
    (sub : quiet G ⊆ R) (keep : highSet G ⊆ R)
    (small : liveExcess G R + 8*Rᶜ.card ≤ 49) (odd : 61 ≤ Pair.total G .odd)
    (cur : Legal u Rᶜ.card (live G R).card (liveExcess G R) (liveDebt G R))
    (claim : B Rᶜ.card (live G R).card (liveExcess G R) (liveDebt G R) v) :
    3*(v+4) + leafWidth G R ≤ 3*residualW G R + 9*(stars G).card := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  induction R using Finset.strongInductionOn generalizing v with
  | _ R ih =>
    obtain ⟨x,hx,q,y,r,qle,rfl,loss,last,future⟩ :=
      choose_step hd hu (closed _ _ _ _ _ cur claim)
    let S := R.erase x
    have change : S.card + 1 = R.card := card_erase_add_one (live_subset _ _ hx)
    have len : Sᶜ.card = Rᶜ.card + 1 := by
      have := card_le_univ R
      rw [card_compl,card_compl]
      omega
    have rest : quiet G ⊆ S := quiet_kept sub hx
    have kept : highSet G ⊆ S := high_kept hd keep hx
    have price := price_step hx sub
    let cost := 36-4*(5-residualBare G R x)+2*q
    have due : 3*(v-cost+4) + leafWidth G S ≤ 3*residualW G S + 9*(stars G).card := by
      rcases (live G S).eq_empty_or_nonempty with gone|more
      · have := cur.low
        have := cur.energy
        have := cur.minimum
        have final := plus_one hd h4 cap kept rest gone len (by omega) (by omega) odd
        unfold cost
        omega
      let c := (live G R \ live G S).card
      have size : (live G S).card + c = (live G R).card := by
        have h := live_mono G (show S ⊆ R from erase_subset _ _)
        unfold c
        rw [card_sdiff_of_subset h]
        have := card_le_card h
        omega
      have paid : liveExcess G S + drop c q ≤ liveExcess G R := step_drop h4 hx qle
      have legal := step_legal hd hu cur more len size (le_trans (Nat.le_add_left 1 r) loss) paid
      have eight : 8 ≤ drop c q := by unfold drop; split <;> omega
      have next : liveExcess G S + 8*Sᶜ.card ≤ 49 := by omega
      apply ih S (erase_ssubset (live_subset G R hx)) rest kept next legal
      have eq : (live G R).card - c = (live G S).card := by omega
      rw [len,← eq]
      refine future c _ _ loss ?_ paid (Nat.le_sub_of_add_le (liveDebt_step hd hx))
      rw [eq,← len]
      exact legal
    unfold cost S at due
    omega

theorem gain (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ x, SharedRoot G x 13)
    (hu : (densePool G univ).card ≤ u)
    (small : poolExcess G ≤ 49) (odd : 61 ≤ Pair.total G .odd)
    (cur : Legal u 0 (live G univ).card (liveExcess G univ) (poolShortfall G))
    (claim : Win u 0 (live G univ).card (liveExcess G univ) (poolShortfall G) v) :
    3*(v+4) ≤ Flow.afterLeaves X := by
  have paid := bonus_follow h4 cap hu (win_closed _) (subset_univ _) (subset_univ _)
    (by simpa only [compl_univ,card_empty,mul_zero,add_zero] using (excess_le_pool G).trans small)
    odd (v:=v) (by simpa only [compl_univ,card_empty,liveDebt_univ] using cur)
    (by simpa only [compl_univ,card_empty,liveDebt_univ] using claim)
  have := leafWidth_univ G X
  unfold Flow.afterLeaves
  omega

#print axioms bonus_follow
#print axioms gain
end Erdos151.Order67.G11Core.Surge
