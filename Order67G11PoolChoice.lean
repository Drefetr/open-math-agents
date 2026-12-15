import Order67G11LiveCount
import Order67G11LivePayment

/-! Choose a deletion before knowing the final length of the path.
When no deletion can leave a live vertex, we can use the whole pool
even for the path that normally requires two light neighbours. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)} {R : Finset (Fin n)}
  {m r : Nat}

theorem poolPrice_mono {k l d δ E e i : Nat} (pos : 0 < k) (kl : k ≤ l)
    (hd : δ ≤ d) (he : e ≤ E) :
    poolPrice k d e i ≤ poolPrice l δ E i := by
  unfold poolPrice
  apply Nat.sub_le_sub_left
  apply min_le_min le_rfl
  apply min_le_min
  · apply Nat.mul_le_mul_left
    exact (Nat.div_le_div_right (show δ+5*i ≤ d+5*i by omega)).trans
      (Nat.div_le_div_left kl pos)
  · exact (Nat.div_le_div_right (show 4*δ-E+28*i ≤ 4*d-e+28*i by omega)).trans
      (Nat.div_le_div_left kl pos)

theorem poolCount_pos {t u E : Nat} (hm : 0 < m) (ht : m ≤ t)
    (ok : r = 0 ∨ 8*u < 7*m) : 0 < poolCount r t u E := by
  unfold poolCount
  split <;> omega

theorem pool_min (size : ∀ J, Critical G J → m ≤ (active J).card)
    (ne : (live G R).Nonempty) : m ≤ (live G R).card := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨J,c,sub,_⟩ := mem_live.mp hx
  exact (size J c).trans (card_le_card (c.live sub))

def poolWeight (r t e : Nat) := if r = 0 then 4*t+9*e else 5*t+4*e
def poolRate (r : Nat) := if r = 0 then 76 else 87
def poolDrop (r : Nat) := if r = 0 then 9 else 19

theorem poolWeight_mono {t t' e e' : Nat} (ht : t ≤ t') (he : e ≤ e') :
    poolWeight r t e ≤ poolWeight r t' e' := by
  unfold poolWeight
  split <;> omega

noncomputable def actualPrice (G : SimpleGraph (Fin n)) (r m j i : Nat) :=
  stepPrice r m (live G univ).card (densePool G univ).card
    (poolExcess G) (poolShortfall G) j i

noncomputable def remainingWeight (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (r : Nat) :=
  poolWeight r (live G R).card (liveExcess G R)

noncomputable def chosenRule (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (m r : Nat) :=
  if liveEnergy G R < m+11 then 0 else r

private theorem pool_reduction (h4 : G.CliqueFree 4)
    (size : ∀ J, Critical G J → m ≤ (active J).card) (hr : r = 0 ∨ r = 2)
    {x : Fin n} (hx : x ∈ offers G R (chosenRule G R m r))
    (ne : (live G (R.erase x)).Nonempty) :
    (live G (R.erase x)).card + (r+1) ≤ (live G R).card ∧
    liveEnergy G (R.erase x) + poolDrop r ≤ liveEnergy G R ∧
    remainingWeight G (R.erase x) r + poolRate r ≤ remainingWeight G R r := by
  have loss := offers_loss hx
  have cut := liveEnergy_drop h4 (erase_subset x R) (card_pos.mp (by omega))
  have added := card_sdiff_of_subset (live_mono G (erase_subset x R))
  have floor : m+2 ≤ liveEnergy G (R.erase x) :=
    Nat.add_le_add (pool_min size ne) (live_minimum ne).2.1
  have must : ¬ liveEnergy G R < m+11 := by
    dsimp only at cut
    split_ifs at cut <;> omega
  rw [chosenRule,if_neg must] at loss
  have single := liveWeight_drop h4 (mem_filter.mp hx).1
  unfold liveWeight at single
  unfold remainingWeight poolRate poolWeight poolDrop
  dsimp only [liveEnergy] at cut ⊢
  rcases hr with rfl|rfl <;> norm_num <;> split_ifs at cut <;> omega

private theorem price_after_choice (hm : 0 < m)
    (ok : r = 0 ∨ 8*(densePool G univ).card < 7*m)
    (fuel : liveEnergy G R + Rᶜ.card * poolDrop r ≤ poolEnergy G)
    {j : Nat} (stock : m + (j-1-Rᶜ.card)*(r+1) ≤ (live G R).card) :
    actualPrice G r m j Rᶜ.card ≤
      poolPrice (poolCount (chosenRule G R m r) (live G R).card (densePool G univ).card
        (poolExcess G)) (poolShortfall G) (poolExcess G) Rᶜ.card := by
  have upper : m ≤ (live G R).card := le_trans (Nat.le_add_right _ _) stock
  have mono := card_le_card (live_mono G (subset_univ R))
  have small : m ≤ currentSize r (live G univ).card m j Rᶜ.card ∧
      currentSize r (live G univ).card m j Rᶜ.card ≤ (live G R).card := by
    unfold currentSize
    split
    · next h =>
      have eq : R = univ := by
        have empty : Rᶜ = ∅ := card_eq_zero.mp h
        apply eq_univ_of_forall
        intro v
        by_contra h
        exact notMem_empty v (empty ▸ (mem_compl.mpr h))
      rw [eq]
      omega
    · exact ⟨Nat.le_add_right _ _,stock⟩
  have eq := pool_add G
  have full : currentRule r ((live G univ).card + poolExcess G) m j Rᶜ.card = 0 →
      chosenRule G R m r = 0 := by
    unfold currentRule chosenRule
    by_cases zero : r = 0
    · simp [zero]
    have cost : poolDrop r = 19 := if_neg zero
    rw [cost,mul_comm] at fuel
    split_ifs <;> omega
  unfold actualPrice stepPrice
  refine poolPrice_mono (poolCount_pos hm small.1 ?_) ?_ le_rfl le_rfl
  · unfold currentRule
    split <;> omega
  · refine (poolCount_mono small.2).trans ?_
    unfold poolCount
    split_ifs <;> omega

theorem choose_pool (h4 : G.CliqueFree 4) (hd : ∀ y, G.degree y ≤ 13)
    (hm : 0 < m) (size : ∀ J, Critical G J → m ≤ (active J).card)
    (hr : r = 0 ∨ r = 2) (ok : r = 0 ∨ 8*(densePool G univ).card < 7*m)
    (sub : stars G ⊆ R) (low : ∀ y ∈ Rᶜ, bareDegree G y ≤ 5)
    (ne : (live G R).Nonempty)
    (fuel : liveEnergy G R + Rᶜ.card * poolDrop r ≤ poolEnergy G) :
    ∃ x ∈ live G R, let S := R.erase x
      ((live G S).Nonempty →
        (live G S).card + (r+1) ≤ (live G R).card ∧
        liveEnergy G S + poolDrop r ≤ liveEnergy G R ∧
        remainingWeight G S r + poolRate r ≤ remainingWeight G R r) ∧
      ∀ j, m + (j-1-Rᶜ.card)*(r+1) ≤ (live G R).card →
        residualW G S + starWidth G R + actualPrice G r m j Rᶜ.card ≤
          residualW G R + starWidth G S := by
  have rule : chosenRule G R m r = 0 ∨ chosenRule G R m r = 2 := by
    unfold chosenRule
    split <;> omega
  have enough : chosenRule G R m r = 0 ∨ 8*(densePool G univ).card < 7*m := by
    unfold chosenRule
    split <;> omega
  have bound := poolCount_le G R hd rule
  obtain ⟨x,hx,price⟩ := pool_step hd sub low (filter_subset _ _)
    (poolCount_pos hm (pool_min size ne) enough) bound
  refine ⟨x,(mem_filter.mp hx).1,pool_reduction h4 size hr hx,?_⟩
  intro j stock
  exact (Nat.add_le_add_left (price_after_choice hm ok fuel stock) _).trans price

#print axioms choose_pool
end Erdos151.Order67.G11Core
