import Order67G11FlowLegal
import Order67G11LeafWidth
import Order67G11Slope
import Order67G11TriangleSevenCoverage

/-! Each step uses the certified rule on the current live vertices.
The same chosen vertex pays the stated price and bounds the next
cardinality, excess and debt. The labels always come from G. -/
namespace Erdos151.Order67.G11Core.Flow
open Finset SimpleGraph G11 Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} {u : Nat}
open G11.TriangleSeven

variable {B : Goal} {v : Nat}

private theorem choose_step (hd : ∀ z, G.degree z ≤ 13)
    (hu : (densePool G univ).card ≤ u) {P : Nat → Nat → Nat → Prop}
    (h : Rule u (live G R).card (liveExcess G R) (liveDebt G R) P) :
    ∃ x ∈ live G R, ∃ q y r, q ≤ insideMarked G (live G R) x - 8 ∧
      y = 5 - residualBare G R x ∧ r+1 ≤ (live G R \ live G (R.erase x)).card ∧ P q y r := by
  rcases h with ⟨a,b,m,h,z,bad,hit⟩|⟨r,k,hr,pos,size,enough⟩
  · exact slope_select_offset hd hu le_rfl bad (by rw [add_comm (a * _)] at hit; exact hit)
  · exact slope_r_select hd hu le_rfl hr pos size enough

private theorem terminal (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (sub : quiet G ⊆ R) (done : live G R = ∅) {j : Nat} (count : Rᶜ.card = j)
    (lo : 1 ≤ j) (hi : j ≤ 7) :
    12*triangle j + leafWidth G R ≤ 3*residualW G R + 9*(stars G).card := by
  obtain ⟨t,row,paid⟩ := residualW_leaf_lower G R (seven_covered (by decide : 13 ≤ 13))
    sub cap (good_of_live_empty h4 done)
  have eq : R.card = 67-j := by
    have h := card_le_univ R
    rw [Fintype.card_fin] at h
    rw [card_compl,Fintype.card_fin] at count
    omega
  have lookup : (sevenRow 13)[67-j]? = some (triangle j) := by
    interval_cases j <;> decide +kernel
  rw [eq] at row
  rw [Option.some.inj (lookup.symm.trans row)]
  exact paid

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

theorem follow (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hu : (densePool G univ).card ≤ u) (closed : Closed u B)
    (sub : quiet G ⊆ R)
    (cur : Legal u Rᶜ.card (live G R).card (liveExcess G R) (liveDebt G R))
    (claim : B Rᶜ.card (live G R).card (liveExcess G R) (liveDebt G R) v) :
    3*v + leafWidth G R ≤ 3*residualW G R + 9*(stars G).card := by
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
    have rest : quiet G ⊆ S := by
      intro y hy
      refine mem_erase.mpr ⟨?_,sub hy⟩
      exact fun h => disjoint_left.mp (quiet_live_disjoint G R) (h ▸ hy) hx
    have price := leafPrice_step hx sub
    let cost := 36-4*(5-residualBare G R x)+q
    have due : 3*(v-cost) + leafWidth G S ≤ 3*residualW G S + 9*(stars G).card := by
      rcases (live G S).eq_empty_or_nonempty with gone|more
      · have := cur.low
        have := cur.energy
        have := cur.minimum
        have final := terminal h4 cap rest gone len (by omega) (by omega)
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
      apply ih S (erase_ssubset (live_subset G R hx)) rest legal
      have eq : (live G R).card - c = (live G S).card := by omega
      rw [len,← eq]
      refine future c _ _ loss ?_ paid (Nat.le_sub_of_add_le (liveDebt_step hd hx))
      rw [eq,← len]
      exact legal
    unfold cost S at due
    omega

#print axioms follow
end Erdos151.Order67.G11Core.Flow