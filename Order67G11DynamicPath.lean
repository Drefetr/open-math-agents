import Order67G11DynamicBest
import Order67G11DynamicCount
import Order67G11PoolEnergy
import Order67G11PoolPath
import Order67G11TriangleSevenCoverage

/-! Realise each choice of rule on the current live set. The step price
and the number of vertices forced out of that set belong to the same
deletion. No consistency condition on choices at different steps is
needed beyond restricting the remaining vertices. -/
namespace Erdos151.Order67.G11Core.Dynamic
open Finset SimpleGraph G11 G11.TriangleSeven Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)}

private theorem zero_bill (sub : stars G ⊆ R) :
    starWidth G R ≤ residualW G R + 3*(stars G).card := by
  apply le_trans _ (Nat.le_add_right _ _)
  rw [residualW_sum]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (f := insideMarked G R)
    sub (fun _ _ _ => Nat.zero_le _)) ?_
  refine sum_le_sum fun x _ => le_trans (card_le_card ?_) (Nat.le_add_right _ _)
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩

private theorem terminal (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (sub : stars G ⊆ R) (done : live G R = ∅) {j : Nat} (count : Rᶜ.card = j)
    (lo : 1 ≤ j) (hi : j ≤ 7) :
    4*PoolScan.triangle j + starWidth G R ≤ residualW G R + 3*(stars G).card := by
  obtain ⟨t,row,paid⟩ := residualW_width_lower G R (seven_covered (by decide : 13 ≤ 13))
    sub cap (good_of_live_empty h4 done)
  have eq : R.card = 67-j := by
    have h := card_le_univ R
    rw [Fintype.card_fin] at h
    rw [card_compl,Fintype.card_fin] at count
    omega
  have lookup : (sevenRow 13)[67-j]? = some (PoolScan.triangle j) := by
    interval_cases j <;> decide +kernel
  rw [eq] at row
  rw [Option.some.inj (lookup.symm.trans row)]
  exact paid

private theorem sizes_after {a t T b c : Nat}
    (h : b + c = a) (ht : t ≤ a) (hT : a ≤ T) (hb : 21 ≤ b) :
    max 21 (t-c) ≤ b ∧ b ≤ T-c := by omega

set_option maxRecDepth 8192 in
private theorem follow (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (size : ∀ J, Critical G J → 21 ≤ (active J).card)
    {u l d : Nat} (hu : (densePool G univ).card ≤ u)
    (hl : l ≤ poolExcess G) (hd : poolShortfall G ≤ d)
    (fuel : Nat) (R : Finset (Fin 67)) (steps : fuel + Rᶜ.card ≤ 7)
    (sub : stars G ⊆ R) (low : ∀ y ∈ Rᶜ, bareDegree G y ≤ 5)
    (ne : (live G R).Nonempty)
    {t T e : Nat} (ht : t ≤ (live G R).card) (hT : (live G R).card ≤ T)
    (he : liveExcess G R ≤ e) :
    solve u l d fuel Rᶜ.card t T e + starWidth G R ≤ residualW G R + 3*(stars G).card := by
  induction fuel generalizing R t T e with
  | zero => simpa only [solve,zero_add] using zero_bill sub
  | succ fuel ih =>
    have base := zero_bill sub
    suffices h : solve u l d (fuel+1) Rᶜ.card t T e ≤
        residualW G R + 3*(stars G).card - starWidth G R by omega
    rw [solve]
    apply best_upper
    intro r later hr last future
    let k := dynamicCount r t u e
    by_cases zero : k = 0
    · simp only [quoteAt,show dynamicCount r t u e = 0 from zero,if_true,Nat.zero_le]
    have deg (v : Fin 67) : G.degree v ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have pos : 0 < k := Nat.pos_of_ne_zero zero
    have count : k ≤ (internalOffers G R r).card :=
      (dynamicCount_mono ht hu he).trans (dynamicCount_le G R deg hr)
    obtain ⟨x,hx,bill⟩ := pool_step deg sub low (filter_subset _ _) pos count
    have liveX : x ∈ live G R := (mem_filter.mp hx).1
    let S := R.erase x
    have change : S.card + 1 = R.card := card_erase_add_one (live_subset _ _ liveX)
    have len : Sᶜ.card = Rᶜ.card + 1 := by
      have := card_le_univ R
      rw [card_compl,card_compl]
      omega
    have rest : stars G ⊆ S := by
      intro y hy
      refine mem_erase.mpr ⟨?_,sub hy⟩
      exact fun h => disjoint_left.mp (stars_live_disjoint G R) (h ▸ hy) liveX
    have nextLow : ∀ y ∈ Sᶜ, bareDegree G y ≤ 5 := by
      intro y hy
      by_cases eq : y = x
      · subst y
        exact live_low deg liveX
      exact low y (mem_compl.mpr fun h => mem_compl.mp hy (mem_erase.mpr ⟨eq,h⟩))
    have due : later + starWidth G S ≤ residualW G S + 3*(stars G).card := by
      by_cases gone : live G S = ∅
      · exact (Nat.add_le_add_right last _).trans
          (terminal h4 cap rest gone len (by omega) (by omega))
      have more := nonempty_iff_ne_empty.mpr gone
      let c := (live G R \ live G S).card
      have loss : r+1 ≤ c := internal_loss hx
      have eq : (live G S).card + c = (live G R).card := by
        have h := live_mono G (show S ⊆ R from erase_subset _ _)
        unfold c
        rw [card_sdiff_of_subset h]
        have := card_le_card h
        omega
      have drop : liveExcess G S + energyDrop c ≤ liveExcess G R :=
        pool_energy_drop h4 size (erase_subset _ _) (card_pos.mp (by change 0 < c; omega))
      have minS := pool_min size more
      have minE := (live_minimum more).2.1
      have ok : 21+c ≤ T ∧ 2+energyDrop c ≤ e := by omega
      have floor := future c loss ok.1
      simp only [if_pos ok,← len] at floor
      have bounds := sizes_after eq ht hT minS
      have remaining : liveExcess G S ≤ e-energyDrop c := Nat.le_sub_of_add_le (drop.trans he)
      exact (Nat.add_le_add_right floor _).trans
        (ih S (by omega) rest nextLow more bounds.1 bounds.2 remaining)
    have price := poolPrice_mono pos le_rfl hd hl (i := Rᶜ.card)
    change (if k = 0 then 0 else poolPrice k d l Rᶜ.card + later) ≤ _
    rw [if_neg zero]
    unfold S at due
    omega

private theorem pay_to_bonus {a b c d w : Nat} (paid : a+b ≤ c+d) (bonus : w+d ≤ b) :
    a ≤ c-w := by omega

theorem solve_le (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (size : ∀ J, Critical G J → 21 ≤ (active J).card)
    (ne : (live G univ).Nonempty) (X : ∀ v, SharedRoot G v 13)
    {fuel : Nat} (depth : fuel ≤ 7) {u l d t T e : Nat} (hu : (densePool G univ).card ≤ u)
    (hl : l ≤ poolExcess G) (hd : poolShortfall G ≤ d)
    (ht : t ≤ (live G univ).card) (hT : (live G univ).card ≤ T)
    (he : poolExcess G ≤ e) : solve u l d fuel 0 t T e ≤ afterStars X := by
  have paid := follow h4 cap size hu hl hd fuel univ (by simpa using depth) (subset_univ _) (by simp)
    ne ht hT ((excess_le_pool G).trans he)
  simp only [compl_univ,card_empty] at paid
  exact pay_to_bonus paid (starWidth_univ G X)

#print axioms solve_le
end Erdos151.Order67.G11Core.Dynamic
