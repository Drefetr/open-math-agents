import Order67G11LowPoint
import Order67G11CoreCharge

/-! Separate the contacts ending in a fixed set of outsiders, then
count the remaining bare and marked incidences through each neighbour. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s : Nat} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))

noncomputable def bareInto (v : Fin n) : Nat := (D.filter (Bare G v)).card

noncomputable def viaOutside (v y : Fin n) : Nat :=
  ((outsiderSet G v \ D).filter fun x => y ∈ contactUTarget G v x).card

theorem charge_subset (v : Fin n) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) (hs : s ≤ 13) :
    strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      4 * (outsiderSet G v ∩ D).card +
      2 * (∑ y ∈ univ.filter (Bare G v), ((outsiderSet G v \ D).filter (Bare G y)).card) +
      ∑ y ∈ markedNbrs G v, (2 * bareDegree G y + viaOutside G D v y) := by
  let S := outsiderSet G v \ D
  let H := outsiderSet G v ∩ D
  have sub : H ⊆ outsiderSet G v := inter_subset_left
  have e : outsiderSet G v \ H = S := by
    ext
    simp [S,H]
  have high := sum_le_sum (s := H) (fun x _ => contactLambda2_le_four (G := G) v x)
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at high
  have b : (∑ x ∈ S, contactB G v x) =
      ∑ y ∈ G.neighborFinset v, (S.filter (Bare G y)).card := by
    unfold contactB
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    rw [show Bare G x y ↔ Bare G y x from ⟨low_bare_flip G,low_bare_flip G⟩]
  have u : (∑ x ∈ S, contactU G v x) ≤ ∑ y ∈ markedNbrs G v, viaOutside G D v y := by
    change _ ≤ ∑ y ∈ markedNbrs G v, (S.filter fun x => y ∈ contactUTarget G v x).card
    have e (x : Fin n) : contactU G v x =
        ((markedNbrs G v).filter fun y => y ∈ contactUTarget G v x).card := by
      rw [contactU_eq_target_card]
      congr 1
      ext y
      exact ⟨fun hy => mem_filter.mpr
        ⟨low_marked_flip G (contactU_witness_marked (mem_filter.mp hy).1 (mem_filter.mp hy).2).1,hy⟩,
        fun h => (mem_filter.mp h).2⟩
    simp_rw [e,card_filter]
    exact le_of_eq sum_comm
  have eB : (G.neighborFinset v).filter (Bare G v) = univ.filter (Bare G v) := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_neighborFinset]
    exact and_iff_right_of_imp (fun h => h.1)
  have eM : (G.neighborFinset v).filter (fun y => ¬Bare G v y) = markedNbrs G v := by
    ext y
    simp [markedNbrs]
  rw [← sum_filter_add_sum_filter_not (G.neighborFinset v) (Bare G v),eB,eM] at b
  have floor := strongContactFloorAt_le_lambdaSum G v h4 cap hs
  rw [cover_outsiders_eq_outsiderSet,← sum_sdiff sub,e,add_comm] at floor
  refine floor.trans ?_
  rw [add_assoc]
  refine Nat.add_le_add high ?_
  refine (sum_le_sum (s := S) (fun x _ => contactLambda2_le (G := G) v x)).trans ?_
  rw [sum_add_distrib,← mul_sum,b,mul_add,add_assoc]
  refine Nat.add_le_add_left ?_ _
  rw [sum_add_distrib,← mul_sum]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (sum_le_sum ?_)) u
  intro y _
  exact card_le_card (filter_subset_filter _ (subset_univ _))

theorem subset_outsiders (v : Fin n) (hv : v ∈ D) :
    (outsiderSet G v ∩ D).card + bareInto G D v + 1 ≤ D.card := by
  have out : outsiderSet G v ∩ D = D.filter fun x => x ≠ v ∧ ¬ G.Adj v x := by
    ext
    simp [outsiderSet,and_comm]
  have one : (D.filter (· = v)).card = 1 := by simp [filter_eq',hv]
  rw [out,← one,bareInto]
  simp only [card_filter,← sum_add_distrib]
  rw [show D.card = ∑ _v ∈ D, 1 by simp]
  apply sum_le_sum
  intro y _
  by_cases h : Bare G v y
  · simp [h,h.1,h.1.ne.symm]
  · by_cases m : y=v
    · subst y; simp [h]
    · by_cases a : G.Adj v y <;> simp [h,m,a]

theorem bareInto_le (y : Fin n) : bareInto G D y ≤ bareDegree G y :=
  card_le_card (filter_subset_filter _ (subset_univ _))

private theorem bare_outside_le (v y : Fin n) :
    ((outsiderSet G v \ D).filter (Bare G y)).card ≤ bareDegree G y - bareInto G D y := by
  let B := univ.filter (Bare G y)
  let H := D.filter (Bare G y)
  have count : (B \ H).card = bareDegree G y - bareInto G D y :=
    card_sdiff_of_subset (filter_subset_filter _ (subset_univ _))
  rw [← count]
  exact card_le_card fun x hx =>
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,fun h =>
      (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_filter.mp h).1⟩

private theorem marked_outside_le (X : ∀ v, SharedRoot G v s) (v y : Fin n) (hy : y ∈ markedNbrs G v) :
    2*bareDegree G y + viaOutside G D v y ≤ markedPrice G X y v := by
  have hv := low_marked_flip G hy
  let e : {x // x ∈ markedNbrs G y} := ⟨v,hv⟩
  let F := (X y).link
  have sub : ((outsiderSet G v \ D).filter fun x => y ∈ contactUTarget G v x) ⊆
      (Fᶜ.neighborFinset e).image Subtype.val := by
    intro x hx
    obtain ⟨ho,hu⟩ := mem_filter.mp hx
    have ne := (mem_filter.mp (mem_sdiff.mp ho).1).2.1
    obtain ⟨hc,z,hz,yz⟩ := mem_filter.mp hu
    obtain ⟨vy,xy⟩ := (mem_filter.mp hc).2
    obtain ⟨vz,xz⟩ := (mem_filter.mp hz).2
    let a : {x // x ∈ markedNbrs G y} := ⟨x,(common_witness_marked hc hz yz).2⟩
    let b : {x // x ∈ markedNbrs G y} :=
      ⟨z,mem_filter.mpr ⟨mem_univ _,yz,not_bare_of_common vy.symm vz⟩⟩
    refine mem_image.mpr ⟨a,(Fᶜ.mem_neighborFinset _ _).mpr
      ⟨fun h => ne (congrArg Subtype.val h.symm),?_⟩,rfl⟩
    have tri : F.CliqueFree 3 := (X y).tri.comap (X y).iso.toCopy.isContained
    exact fun ad => tri _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨ad,(X y).extendsG e b vz,(X y).extendsG a b xz⟩)
  have bound := (card_le_card sub).trans card_image_le
  rw [SimpleGraph.card_neighborFinset_eq_degree,F.degree_compl,Fintype.card_coe] at bound
  unfold markedPrice
  rw [dif_pos hv]
  exact Nat.add_le_add_left bound _


theorem heavy_point (X : ∀ v, SharedRoot G v s) (v : Fin n) (hv : v ∈ D)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hs : s ≤ 13) :
    strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      4 * (D.card - 1 - bareInto G D v) +
      2 * (∑ y ∈ univ.filter (Bare G v), (bareDegree G y - bareInto G D y)) +
      ∑ y ∈ markedNbrs G v, markedPrice G X y v := by
  refine (charge_subset G D v h4 cap hs).trans
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ?_)
      (Nat.mul_le_mul_left _ (sum_le_sum fun y _ => bare_outside_le G D v y)))
      (sum_le_sum (fun y hy => marked_outside_le G D X v y hy)))
  have := subset_outsiders G D v hv
  omega

#print axioms heavy_point

end Erdos151.Order67.G11
