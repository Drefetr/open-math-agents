import Order67G11PoolEnergy
import Order67G11LiveCount
import Order67G11CoreSixLocal
import Order67G11CoreSizeTwentyOne

/-! Restrict the union of live supports. Degree excess is lost both
at deleted vertices and across the cut to surviving vertices. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)} {R S : Finset (Fin n)}

namespace LiveEight

noncomputable def removed (G : SimpleGraph (Fin n)) (R S : Finset (Fin n)) :=
  ∑ x ∈ live G R \ live G S, (insideMarked G (live G R) x - 8)

noncomputable def boundary (G : SimpleGraph (Fin n)) (R S : Finset (Fin n)) :=
  ∑ x ∈ live G R \ live G S, insideMarked G (live G S) x

theorem exact_loss (sub : S ⊆ R) :
    liveExcess G S + removed G R S + boundary G R S = liveExcess G R := by
  have mono := live_mono G sub
  simp only [liveExcess,removed,boundary]
  rw [insideMarked_cross,← sum_sdiff mono (f := fun x => insideMarked G (live G R) x - 8),
    add_comm _ (∑ x ∈ live G R \ live G S, (insideMarked G (live G R) x - 8)),
    add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have := live_degree hx
  have := insideMarked_sdiff G _ mono x
  omega

theorem supports (eight : ∀ Q, Critical G Q →
    8 * (active Q).card + 8 ≤ 2 * Q.edgeFinset.card)
    {Q : SimpleGraph (Fin n)} (c : Critical G Q) {U : Finset (Fin n)}
    (sub : active Q ⊆ U) (inLive : U ⊆ live G R) :
    8 ≤ ∑ x ∈ U, (insideMarked G (live G R) x - 8) := by
  have up := eight Q c
  rw [← sum_degree_active] at up
  have bound : 8 * (active Q).card + 8 ≤
      ∑ x ∈ active Q, (8 + (insideMarked G (live G R) x - 8)) := by
    apply up.trans
    apply sum_le_sum
    intro x hx
    rw [Nat.add_sub_of_le (live_degree (inLive (sub hx)))]
    exact c.degree_inside (sub.trans inLive) _
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at bound
  exact (Nat.le_of_add_le_add_left bound).trans (sum_le_sum_of_subset sub)

theorem minimum (eight : ∀ Q, Critical G Q →
    8 * (active Q).card + 8 ≤ 2 * Q.edgeFinset.card) (ne : (live G R).Nonempty) :
    21 ≤ (live G R).card ∧ 8 ≤ liveExcess G R := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨Q,c,sub,_⟩ := mem_live.mp hx
  exact ⟨c.twenty_one.trans (card_le_card (c.live sub)),supports eight c (c.live sub) Subset.rfl⟩

theorem partial_cut {Q : SimpleGraph (Fin n)} (c : Critical G Q)
    (hR : active Q ⊆ R) (touch : ∃ v ∈ live G R \ live G S, v ∈ active Q)
    (part : ¬ active Q ⊆ live G R \ live G S) :
    8 ≤ boundary G R S := by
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
  exact score


theorem internal_cut (h4 : G.CliqueFree 4) (sub : S ⊆ R)
    (small : (live G R \ live G S).card < 21) :
    let c := (live G R \ live G S).card
    8*c + removed G R S ≤ 2*(c*c/3) + boundary G R S := by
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

  have eq : 8*c + removed G R S =
      2 * J.edgeFinset.card + ∑ x ∈ U, insideMarked G (live G S) x := by
    have count : 8*c = ∑ _x ∈ U, 8 := by rw [sum_const,smul_eq_mul,mul_comm]
    rw [count,show 2 * J.edgeFinset.card = _ from (insideMarked_twice G U).symm,
      removed,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [Nat.add_sub_of_le (live_degree (mem_sdiff.mp hx).1)]
    exact (insideMarked_sdiff G _ (live_mono G sub) x).symm
  exact eq.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)

theorem drop (eight : ∀ Q, Critical G Q →
    8 * (active Q).card + 8 ≤ 2 * Q.edgeFinset.card)
    (h4 : G.CliqueFree 4) (sub : S ⊆ R) {x} (hx : x ∈ live G R \ live G S) :
    let q := insideMarked G (live G R) x - 8
    let c := (live G R \ live G S).card
    liveExcess G S + (if 21 ≤ c then 8 else max (8+q) (8*c+2*q-2*(c*c/3))) ≤
      liveExcess G R := by
  intro q c
  have loss := exact_loss (G:=G) sub
  have qle : q ≤ removed G R S :=
    single_le_sum (f:=fun y => insideMarked G (live G R) y - 8) (fun _ _ => Nat.zero_le _) hx
  obtain ⟨Q,crit,hR,av⟩ := mem_live.mp (mem_sdiff.mp hx).1
  by_cases all : active Q ⊆ live G R \ live G S
  · have ub : 21 ≤ c := crit.twenty_one.trans (card_le_card all)
    have paid : 8 ≤ removed G R S := supports eight crit all sdiff_subset
    rw [if_pos ub]
    omega
  have cross := partial_cut crit hR ⟨x,hx,av⟩ all
  split
  · omega
  · next hs =>
    have exact' := internal_cut h4 sub (lt_of_not_ge hs)
    dsimp only at exact'
    unfold c
    omega

#print axioms minimum
#print axioms drop
end LiveEight
end Erdos151.Order67.G11Core
