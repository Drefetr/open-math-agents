import Order67G11PoolChoice

/-! After the final deletion we know the path length. The induction
charges all earlier steps using that same final length. This allows the
available number of choices to increase for the first steps of long paths. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph G11 Generalisation12.Luna
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
  (floors : List Nat) (m r : Nat)

def PathResult (j t : Nat) : Prop :=
  Rᶜ.card < j ∧ floors[n-j]? = some t ∧
  m + (j-1-Rᶜ.card)*(r+1) ≤ (live G R).card ∧
  m + 2 + (j-1-Rᶜ.card) * poolDrop r ≤ liveEnergy G R ∧
  poolWeight r m 2 + (j-1-Rᶜ.card) * poolRate r ≤ remainingWeight G R r ∧
  4*t + starWidth G R + ∑ p ∈ range j, actualPrice G r m j p ≤
    residualW G R + 3*(stars G).card + ∑ p ∈ range Rᶜ.card, actualPrice G r m j p

variable {G R floors m r}

private theorem back_one {S : Finset (Fin n)} {j t : Nat}
    (count : Sᶜ.card = Rᶜ.card+1) (later : PathResult G S floors m r j t)
    (shrink : (live G S).card + (r+1) ≤ (live G R).card)
    (drop : liveEnergy G S + poolDrop r ≤ liveEnergy G R)
    (rate : remainingWeight G S r + poolRate r ≤ remainingWeight G R r)
    (price : m + (j-1-Rᶜ.card)*(r+1) ≤ (live G R).card →
      residualW G S + starWidth G R + actualPrice G r m j Rᶜ.card ≤
        residualW G R + starWidth G S) : PathResult G R floors m r j t := by
  obtain ⟨lt,row,stock,time,paid,lower⟩ := later
  have left : j-1-Rᶜ.card = j-1-Sᶜ.card+1 := by omega
  have enough : m+(j-1-Rᶜ.card)*(r+1) ≤ (live G R).card := by
    rw [left,Nat.add_mul,one_mul]
    omega
  refine ⟨by omega,row,enough,?_,?_,?_⟩
  · rw [left,Nat.add_mul,one_mul]
    omega
  · rw [left,Nat.add_mul,one_mul]
    omega
  · have := price enough
    rw [count,sum_range_succ] at lower
    omega

private theorem last_one {S : Finset (Fin n)}
    (covered : Scalar.Covers (TriangleFloor.Feasible 13) floors)
    (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (size : ∀ J, Critical G J → m ≤ (active J).card)
    (ne : (live G R).Nonempty) (sub : stars G ⊆ S)
    (count : Sᶜ.card = Rᶜ.card+1) (done : live G S = ∅)
    (price : ∀ j, m + (j-1-Rᶜ.card)*(r+1) ≤ (live G R).card →
      residualW G S + starWidth G R + actualPrice G r m j Rᶜ.card ≤
        residualW G R + starWidth G S) :
    ∃ j t, PathResult G R floors m r j t := by
  obtain ⟨t,row,bound⟩ := residualW_width_lower G S covered sub cap (good_of_live_empty h4 done)
  have card : n-Sᶜ.card = S.card := by
    have h := card_le_univ S
    rw [Fintype.card_fin] at h
    rw [card_compl,Fintype.card_fin]
    omega
  have enough := pool_min size ne
  have ex := (live_minimum ne).2.1
  have w : poolWeight r m 2 ≤ remainingWeight G R r := poolWeight_mono enough ex
  have len : Sᶜ.card-1-Rᶜ.card = 0 := by omega
  have cost := price Sᶜ.card (by simpa only [len,zero_mul,add_zero] using enough)
  refine ⟨Sᶜ.card,t,by omega,by rwa [card],?_,?_,?_,?_⟩
  · simpa only [len,zero_mul,add_zero] using enough
  · simpa only [len,zero_mul,add_zero] using
      (show m+2 ≤ liveEnergy G R from Nat.add_le_add enough ex)
  · simpa only [len,zero_mul,add_zero] using w
  · rw [count] at cost ⊢
    rw [sum_range_succ]
    omega

private theorem follow_pool (covered : Scalar.Covers (TriangleFloor.Feasible 13) floors)
    (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hm : 0 < m) (size : ∀ J, Critical G J → m ≤ (active J).card)
    (hr : r = 0 ∨ r = 2) (ok : r = 0 ∨ 8*(densePool G univ).card < 7*m)
    (fuel : Nat) (R : Finset (Fin n)) (small : R.card ≤ fuel)
    (sub : stars G ⊆ R) (low : ∀ y ∈ Rᶜ, bareDegree G y ≤ 5)
    (ne : (live G R).Nonempty)
    (budget : liveEnergy G R + Rᶜ.card * poolDrop r ≤ poolEnergy G) :
    ∃ j t, PathResult G R floors m r j t := by
  induction fuel generalizing R with
  | zero =>
    obtain ⟨x,hx⟩ := ne
    have := card_pos.mpr (show R.Nonempty from ⟨x,live_subset _ _ hx⟩)
    omega
  | succ fuel ih =>
    have hd (v : Fin n) : G.degree v ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    obtain ⟨x,hx,drop,charge⟩ := choose_pool h4 hd hm size hr ok sub low ne budget
    let S := R.erase x
    have next : S.card+1 = R.card := card_erase_add_one (live_subset _ _ hx)
    have count : Sᶜ.card = Rᶜ.card+1 := by
      have := card_le_univ R
      rw [card_compl,card_compl]
      omega
    have rest : stars G ⊆ S := by
      intro y hy
      refine mem_erase.mpr ⟨?_,sub hy⟩
      exact fun e => disjoint_left.mp (stars_live_disjoint G R) (e ▸ hy) hx
    by_cases done : live G S = ∅
    · exact last_one covered h4 cap size ne rest count done charge
    have more := nonempty_iff_ne_empty.mpr done
    obtain ⟨shrink,time,rate⟩ := drop more
    have future : liveEnergy G S + Sᶜ.card * poolDrop r ≤ poolEnergy G := by
      rw [count,Nat.add_mul,one_mul]
      unfold S
      omega
    have nextLow : ∀ y ∈ Sᶜ, bareDegree G y ≤ 5 := by
      intro y hy
      by_cases e : y = x
      · subst y
        exact live_low hd hx
      exact low y (mem_compl.mpr fun h => mem_compl.mp hy (mem_erase.mpr ⟨e,h⟩))
    obtain ⟨j,t,later⟩ := ih S (by omega) rest nextLow more future
    exact ⟨j,t,back_one count later shrink time rate (charge j)⟩

def PoolLower (floors : List Nat) (n m r t u E δ W : Nat) : Prop :=
  ∃ j z, 1 ≤ j ∧ floors[n-j]? = some z ∧
    m + (j-1)*(r+1) ≤ t ∧ m + 2 + (j-1)*poolDrop r ≤ t+E ∧
    poolWeight r m 2 + (j-1)*poolRate r ≤ poolWeight r t E ∧
    4*z + ∑ i ∈ range j, stepPrice r m t u E δ j i ≤ W

noncomputable def afterStars (X : ∀ v, SharedRoot G v 13) : Nat :=
  residualW G univ - ∑ v, starBonus (G.degree v) (bareDegree G v) (X v).I.card

theorem pool_lower (covered : Scalar.Covers (TriangleFloor.Feasible 13) floors)
    (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hm : 0 < m) (size : ∀ J, Critical G J → m ≤ (active J).card)
    (hr : r = 0 ∨ r = 2) (ok : r = 0 ∨ 8*(densePool G univ).card < 7*m)
    (ne : (live G univ).Nonempty) (X : ∀ v, SharedRoot G v 13) :
    PoolLower floors n m r (live G univ).card (densePool G univ).card
      (poolExcess G) (poolShortfall G) (afterStars X) := by
  have first : liveEnergy G univ ≤ poolEnergy G := by
    rw [← pool_add]
    exact Nat.add_le_add_left (excess_le_pool G) _
  obtain ⟨j,z,lt,row,num,steps,wt,bill⟩ := follow_pool covered h4 cap hm size hr ok n univ
    (by simp) (subset_univ _) (by simp) ne (by simpa using first)
  simp only [compl_univ,card_empty,Nat.sub_zero,sum_range_zero,add_zero] at lt num steps wt bill
  have stars := starWidth_univ G X
  have eq := pool_add G
  unfold actualPrice at bill
  refine ⟨j,z,lt,row,num,by omega,wt.trans (poolWeight_mono le_rfl (excess_le_pool G)),?_⟩
  unfold afterStars
  omega

#print axioms pool_lower
end Erdos151.Order67.G11Core
