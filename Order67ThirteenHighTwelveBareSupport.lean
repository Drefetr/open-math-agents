import Order67ThirteenHighTwelveLocalEndpointBudget
import Order67ThirteenHighTenJointBounds
import Order67ThirteenHighTwelveWeightedNoAOriginal

/-! Bare-row and maximum support budgets on the thirteen original highs. -/
namespace Erdos151.Order67.LocalEndpoint.Endpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem all_high_shortages (e : Endpoint G H I) (ctx : ManyHigh.Context G H) (hH : H.card = 13) :
    e.floor + e.deficit + e.lowExcess + (∑ y ∈ H \ e.J, (2 - bareContacts G (e.J ∩ H) y)) ≤
      5 * e.J.card + 26 + e.markCount := by
  have hE := e.exact_balance ctx hH
  rw [TerminalIdentity.selected_low_contacts e.independent H] at hE
  have hEach (v : Fin 67) (_ : v ∈ H \ e.J) :
      2 - bareContacts G (e.J ∩ H) v ≤ e.retainedLow v + (2 - e.totalContacts v) := by
    have hp := bareContacts_partition (G := G) (I := e.J) (H := H) v
    change e.retainedLow v + _ = e.totalContacts v at hp
    omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib] at hSum
  change effective G e.J + (∑ v ∈ H \ e.J, e.retainedLow v) + _ + e.lowExcess +
    (∑ v ∈ H \ e.J, (2 - e.totalContacts v)) + e.deficit = _ at hE
  have hf := e.floor_le ctx
  omega

theorem bare_row_support_bounds {x : Fin 67} (e : Endpoint G H (bareRow G x))
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hx : x ∈ H) (hb : 7 ≤ bareDegree G x) :
    let n := e.J.card
    let u := e.steps
    let b := bareDegree G x
    let t := bareContacts G (e.J ∩ H) x
    let q := b - u - t
    9 ≤ n ∧ n ≤ 12 ∧ n = b + u ∧ x ∉ e.J ∧
      bareContacts G H x ≤ t + u ∧ e.width ≤ t + 2*u ∧ q ≤ n - e.width ∧
      (e.floor - 5*n) + RankTenJoint.bareHighExcess G H e.J + ((b-u) - max 2 t) ≤ RankTenJoint.gradeBonus G H e.J ∧
      e.floor + e.deficit + max q (2-t) +
        (∑ y ∈ (H \ e.J).erase x, (2 - bareContacts G (e.J ∩ H) y)) ≤ 5*n + 26 + e.markCount := by
  intro n u b t q
  obtain ⟨hs,hw,_,hr⟩ := e.bare_row_bounds
  have hmax := e.independent.card_le_indepNum.trans_eq hAlpha
  have hTop : n ≤ 12 := hmax
  have hPos : 0 < bareContacts G e.J x := by change 0 < e.totalContacts x; omega
  obtain ⟨v,hv⟩ := card_pos.mp hPos
  have hxJ : x ∉ e.J := fun hh => e.independent hh (mem_filter.mp hv).1 (mem_filter.mp hv).2.1.ne (mem_filter.mp hv).2.1
  have hxO : x ∈ H \ e.J := mem_sdiff.mpr ⟨hx,hxJ⟩
  have hDegree (v : Fin 67) (_ : v ∈ e.J) : G.degree v ≤ 13 := by
    simpa using ctx.no14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree v)
  have hCost := RankTenJoint.ordinary_cost_bound (H := H) ctx.fourFree e.independent e.isLocal hDegree
  have hOrd : e.totalContacts x ≤ AtMostFiveHigh.ordinaryContacts G e.J x :=
    card_le_card (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩)
  have hEx : AtMostFiveHigh.ordinaryContacts G e.J x - 2 ≤ RankTenJoint.ordinaryExcess G e.J :=
    single_le_sum (s := univ \ e.J) (f := fun y => AtMostFiveHigh.ordinaryContacts G e.J y - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hxJ⟩)
  have hN : 9 ≤ e.J.card := JointArithmetic.local_order hb
    (by omega : 2 * bareDegree G x ≤ e.J.card + AtMostFiveHigh.ordinaryContacts G e.J x)
    (by omega : AtMostFiveHigh.ordinaryContacts G e.J x ≤ RankTenJoint.ordinaryExcess G e.J + 2)
    (by omega : 134 + RankTenJoint.ordinaryExcess G e.J ≤ 17*e.J.card)
  have hf := e.floor_cases hN hAlpha
  have hFloor := e.floor_le ctx
  have hF : 5*n + (e.floor - 5*n) ≤ effective G e.J := by
    change 5*e.J.card + (e.floor - 5*e.J.card) ≤ _
    rcases hf with h | h | h | h <;> omega
  have hRaw := RankTenJoint.raw_joint_root ctx hHigh e.independent hxO hF
    (show b-u ≤ bareContacts G e.J x by change bareDegree G x - e.steps ≤ e.totalContacts x; omega)
  have hOld : (bareRow G x ∩ H) ∩ e.J = (e.J ∩ H).filter (Bare G x) := by
    ext y
    simp only [mem_inter,mem_filter,bareRow,mem_univ,true_and]
    tauto
  have hp := card_sdiff_add_card_inter (bareRow G x ∩ H) e.J
  rw [hOld,(ManyHigh.bare_row_cut (G := G) (H := H) x).2] at hp
  change ((bareRow G x ∩ H) \ e.J).card + t = bareContacts G H x at hp
  have hLost := (enlargement_chain_bounds e.chain.toEnlargementChain).2.1
  have hLe := (card_le_card (sdiff_subset_sdiff_left e.J (show bareRow G x ∩ H ⊆ bareRow G x from inter_subset_left))).trans hLost
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
  rw [(ManyHigh.bare_row_cut (G := G) (H := H) x).2] at hCut
  have hPart := bareContacts_partition (G := G) (I := e.J) (H := H) x
  change e.retainedLow x + t = e.totalContacts x at hPart
  have hQ : q ≤ e.retainedLow x := by dsimp [q,b,u]; omega
  have hQL : e.retainedLow x ≤ (e.J \ H).card := card_le_card (filter_subset _ _)
  have hSize := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = n at hSize
  have hAll := e.all_high_shortages ctx hH
  rw [← sum_erase_add (H \ e.J) (fun y => 2 - bareContacts G (e.J ∩ H) y) hxO] at hAll
  have hRoot := e.rooted_budget ctx hH hx hxJ
  change e.floor + e.deficit + e.lowExcess + (_ + (2-t)) ≤ _ at hAll
  refine ⟨hN,hTop,hs,hxJ,by dsimp [u]; omega,by dsimp [u]; omega,by omega,hRaw,?_⟩
  rcases le_total q (2-t) with hh | hh
  · rw [max_eq_right hh]
    omega
  · rw [max_eq_left hh]
    omega

#print axioms all_high_shortages
#print axioms bare_row_support_bounds
end Erdos151.Order67.LocalEndpoint.Endpoint
