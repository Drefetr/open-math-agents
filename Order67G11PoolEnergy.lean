import Order67G11EnergyDrop
import Order67G11LiveDrop

/-! Lower bounds for the loss in internal marked excess across a live-set restriction. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)} {R S : Finset (Fin n)}

private theorem live_whole_drop (sub : S ⊆ R) {Q : SimpleGraph (Fin n)} (c : Critical G Q)
    (lost : active Q ⊆ live G R \ live G S) : liveExcess G S + 2 ≤ liveExcess G R := by
  let U := live G R \ live G S
  let w := fun x => insideMarked G (live G R) x - 8
  obtain ⟨x,hx,dx⟩ := c.large
  have active' : active Q ⊆ live G R := lost.trans sdiff_subset
  have d := dx.trans (c.degree_inside active' x)
  have pos : 1 ≤ ∑ v ∈ U, w v :=
    le_trans (show 1 ≤ w x by unfold w; omega)
      (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (lost hx))
  have mono := live_mono G sub
  have lower : liveExcess G S ≤ ∑ v ∈ live G S, w v :=
    sum_le_sum (fun v _ => Nat.sub_le_sub_right (insideMarked_mono G mono v) 8)
  have total : (∑ v ∈ U, w v) + (∑ v ∈ live G S, w v) = liveExcess G R := sum_sdiff mono
  have hr := liveExcess_add G R
  have hs := liveExcess_add G S
  rw [insideMarked_twice] at hr hs
  omega

private theorem live_partial_drop (sub : S ⊆ R) {Q : SimpleGraph (Fin n)} (c : Critical G Q)
    (hR : active Q ⊆ R) (touch : ∃ v ∈ live G R \ live G S, v ∈ active Q)
    (part : ¬ active Q ⊆ live G R \ live G S) :
    liveExcess G S + 8 ≤ liveExcess G R := by
  let U := live G R \ live G S
  let T := U ∩ active Q
  obtain ⟨v,hv,av⟩ := touch
  have lt : T.card < (active Q).card := by
    apply card_lt_card
    exact ⟨inter_subset_right,fun h => part (h.trans inter_subset_left)⟩
  have cross := c.cut_eight T ⟨v,mem_inter.mpr ⟨hv,av⟩,av⟩ lt
  have score : 8 ≤ ∑ x ∈ U, insideMarked G (live G S) x := by
    refine cross.trans ((sum_le_sum ?_).trans
      (sum_le_sum_of_subset_of_nonneg (show T ⊆ U from inter_subset_left)
        (fun _ _ _ => Nat.zero_le _)))
    intro x _
    apply card_le_card
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    have xy := (Q.mem_neighborFinset _ _).mp a
    have ay := active_of_adj xy
    have h := c.live hR ay
    exact mem_filter.mpr ⟨Classical.byContradiction (fun no =>
      b (mem_inter.mpr ⟨mem_sdiff.mpr ⟨h,no⟩,ay⟩)),c.sub xy⟩
  exact (Nat.add_le_add le_rfl score).trans (liveExcess_mono G R sub)

private theorem live_small_drop (h4 : G.CliqueFree 4) (sub : S ⊆ R)
    (small : (live G R \ live G S).card < 21) :
    let c := (live G R \ live G S).card
    liveExcess G S + (8*c - 2*(c*c/3)) ≤ liveExcess G R := by
  intro c
  let U := live G R \ live G S
  let M := markedGraph (labelOriginal G)
  let J := M.induce (U : Set (Fin n))
  have m4 := h4.anti (show M ≤ G from fun _ _ h => h.1)
  have four : J.CliqueFree (3+1) := m4.comap (Embedding.induce _).isContained
  have tur := four.card_edgeFinset_le
  change J.edgeFinset.card ≤ (Fintype.card U ^ 2 - (Fintype.card U % 3) ^ 2) *
    (3-1) / (2*3) + (Fintype.card U % 3).choose 2 at tur
  rw [Fintype.card_coe] at tur
  have chk : ∀ k : Fin 21, let a := k.val
      (a ^ 2 - (a % 3) ^ 2) * (3-1) / (2*3) + (a % 3).choose 2 ≤ a*a/3 := by
    decide +kernel
  have bound : J.edgeFinset.card ≤ c*c/3 := tur.trans (chk ⟨c,small⟩)
  have cut : 8*c ≤ 2 * J.edgeFinset.card + ∑ x ∈ U, insideMarked G (live G S) x := by
    have count : 8*c = ∑ _x ∈ U, 8 := by rw [sum_const,smul_eq_mul,mul_comm]
    rw [count,show 2 * J.edgeFinset.card = _ from (insideMarked_twice G U).symm,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    unfold U
    rw [insideMarked_sdiff G _ (live_mono G sub)]
    exact live_degree (mem_sdiff.mp hx).1
  have mono := liveExcess_mono G R sub
  unfold U at cut
  omega

theorem pool_energy_drop (h4 : G.CliqueFree 4) (order : ∀ Q, Critical G Q → 21 ≤ (active Q).card)
    (sub : S ⊆ R) (hne : (live G R \ live G S).Nonempty) :
    let c := (live G R \ live G S).card
    liveExcess G S + energyDrop c ≤ liveExcess G R := by
  intro c
  obtain ⟨v,hv⟩ := hne
  obtain ⟨Q,cq,hR,av⟩ := mem_live.mp (mem_sdiff.mp hv).1
  unfold energyDrop
  by_cases lost : active Q ⊆ live G R \ live G S
  · rw [if_pos ((order Q cq).trans (card_le_card lost))]
    exact live_whole_drop sub cq lost
  have eight := live_partial_drop sub cq hR ⟨v,hv,av⟩ lost
  split
  · omega
  · rename_i hs
    have exact' := live_small_drop h4 sub (lt_of_not_ge hs)
    dsimp only at exact'
    unfold c
    omega

#print axioms pool_energy_drop
end Erdos151.Order67.G11Core
