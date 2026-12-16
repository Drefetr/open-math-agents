import Order67G11TwelveClip
import Order67Generalisation13RootInsertion

/-! Complete only high-high pairs. A fixed pure root sharing a neighbour
with each nonadjacent high vertex keeps its entire clipped allowance. -/
namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph G12 PureAnchor
open scoped Classical
local notation "V" => Fin 67

variable {G F : SimpleGraph V} {x : V}

private theorem spare_max {α : Type} [Fintype α] (P : α → Prop) (f : α → Nat)
    (a : α) (h : P a) : ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  obtain ⟨x,hx,top⟩ := exists_max_image (univ.filter P) f
    ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨x,(mem_filter.mp hx).2,fun y hy => top y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

theorem near_completion (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (near : Ten.Near G x) (pure : G.degree x = bareDegree G x) :
    ∃ J : SimpleGraph V, J.CliqueFree 4 ∧ (∀ U, Safe J U → U.card ≤ 13) ∧ Spare J ∧
      J.degree x = bareDegree J x ∧ J.degree x = G.degree x ∧
      highBareContacts J x = highBareContacts G x ∧
      (∑ v ∈ outsiderSet J x, contactLambda2 J x v) + clipSlack J x ≤
      (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  let P := fun F : SimpleGraph V => G ≤ F ∧ F.CliqueFree 4 ∧
    (∀ U, Safe F U → U.card ≤ 13) ∧ (∀ z y, Bare G z y → Bare F z y) ∧
    ∀ u, (u=x ∨ bareDegree G u < 6) → ∀ w, F.Adj u w → G.Adj u w
  have init : P G := ⟨le_rfl,h4,cap,fun _ _ => id,fun _ _ _ => id⟩
  obtain ⟨J,hJ,best⟩ := spare_max P
    (fun F : SimpleGraph V => F.edgeFinset.card) G init
  obtain ⟨sub,four,limit,keep,back⟩ := hJ
  have old (u) (hu : u=x ∨ bareDegree G u < 6) (w) (e : Bare J u w) : Bare G u w :=
    ⟨back u hu w e.1,fun ⟨z,zu,zw⟩ => e.2 ⟨z,sub zu,sub zw⟩⟩
  have was (u) (hi : 6 ≤ bareDegree J u) : 6 ≤ bareDegree G u := by
    by_contra! lo
    apply lo.not_ge
    refine hi.trans (card_le_card ?_)
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,old u (.inr lo) w (mem_filter.mp hw).2⟩
  have spare : Spare J := by
    intro a b ha hb ne no
    by_contra none
    have ae := was a ha
    have be := was b hb
    have avoid : a ≠ x ∧ b ≠ x := by
      constructor
      · rintro rfl
        obtain ⟨y,i,j⟩ := near b be ne (fun h => no (sub h))
        exact none ⟨y,sub i,sub j⟩
      · rintro rfl
        obtain ⟨y,i,j⟩ := near a ae ne.symm (fun h => no (sub h.symm))
        exact none ⟨y,sub j,sub i⟩
    obtain ⟨K,hK,safe,bare,new,adj⟩ := add_bare_edge_with_adjacencies four ne no none
    have next : J ≤ K := fun u v h => (adj u v).mpr (.inl h)
    have pk : P K := by
      refine ⟨sub.trans next,hK,fun U h => limit U (safe U h),fun z y h => bare _ _ (keep z y h),?_⟩
      intro u hu w uw
      rcases (adj u w).mp uw with q|⟨rfl,_⟩|⟨rfl,_⟩
      · exact back u hu w q
      · rcases hu with e|e <;> [exact (avoid.1 e).elim;omega]
      · rcases hu with e|e <;> [exact (avoid.2 e).elim;omega]
    have lt : J < K := lt_of_le_not_ge next (fun h => no (h new.1))
    exact (not_lt_of_ge (best K pk))
      (card_lt_card (edgeFinset_ssubset_edgeFinset.mpr lt))
  have nbr : J.neighborFinset x = G.neighborFinset x := by
    ext u
    simp only [mem_neighborFinset]
    exact ⟨back x (.inl rfl) _,fun e => sub e⟩
  have d : J.degree x = G.degree x := by rw [← card_neighborFinset_eq_degree,nbr,card_neighborFinset_eq_degree]
  have b : ∀ u, Bare J x u ↔ Bare G x u := fun u => ⟨old x (.inl rfl) u,keep x u⟩
  have pj : J.degree x = bareDegree J x := by simp only [d,pure,bareDegree,b]
  have hi : highSet J ⊆ highSet G := fun u hu =>
    mem_filter.mpr ⟨mem_univ _,was u (mem_filter.mp hu).2⟩
  have out : outsiderSet J x = outsiderSet G x := by
    ext y
    simp only [outsiderSet,mem_filter,mem_univ,true_and]
    exact and_congr_right fun _ => not_congr ⟨back x (.inl rfl) _,fun e => sub e⟩
  refine ⟨J,four,limit,spare,pj,d,?_,?_⟩
  · have eq : highSet J = highSet G := by
      apply Subset.antisymm hi
      intro u hu
      refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.trans (card_le_card ?_)⟩
      intro w hw
      exact mem_filter.mpr ⟨mem_univ _,keep _ _ (mem_filter.mp hw).2⟩
    simp only [highBareContacts,eq,b]
  · unfold clipSlack
    rw [out]
    have step (F : SimpleGraph V) : (outsiderSet G x ∩ highSet F) =
        (outsiderSet G x).filter (· ∈ highSet F) := by rw [filter_mem_eq_inter]
    rw [step J,step G,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro u _
    by_cases h : u ∈ highSet G
    · rw [if_pos h]
      have := contactLambda2_le_four (G:=J) x u
      split <;> omega
    have lo : bareDegree G u < 6 := lt_of_not_ge fun a => h (mem_filter.mpr ⟨mem_univ _,a⟩)
    rw [if_neg h,if_neg (fun e => h (hi e)),Ten.pure_cost pure,Ten.pure_cost pj]
    have le : contactB J x u ≤ contactB G x u := by
      unfold contactB
      rw [nbr]
      apply card_le_card
      exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,old u (.inr lo) y (mem_filter.mp hy).2⟩
    omega

#print axioms near_completion
end Erdos151.Order67.G11.Frontier.Transfer
