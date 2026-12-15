import Order67G11SharpStage

/-! Each marked incidence at a high root costs at most sixteen contact
units if the other endpoint is low, and at most twenty-two if it is high.
An ordered pair of distinct high vertices joined by a marked edge also
leaves the pool of nonadjacent high pairs in both clipping inequalities. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n))

noncomputable def markedHighPairs : Finset (Fin n × Fin n) :=
  (highPairs G).filter fun p => p.2 ∈ markedNbrs G p.1

theorem high_pair_partition :
    (bareHighPairs G).card + (nonadjHighPairs G).card + (markedHighPairs G).card =
      contactPairBudget G := by
  have h : (highPairs G).card = contactPairBudget G := by
    rw [card_highPairs,contactPairBudget,Nat.mul_sub_left_distrib,Nat.mul_one]
  rw [← h]
  unfold bareHighPairs nonadjHighPairs markedHighPairs
  simp only [card_filter,← sum_add_distrib]
  rw [show (highPairs G).card = ∑ _p ∈ highPairs G, 1 by simp]
  apply sum_congr rfl
  intro p _
  by_cases hb : Bare G p.1 p.2
  · simp [markedNbrs,hb,hb.1]
  · by_cases ha : G.Adj p.1 p.2 <;> simp [markedNbrs,hb,ha]

theorem card_markedHighPairs :
    (markedHighPairs G).card =
      ∑ v ∈ highSet G, ((markedNbrs G v).filter fun y => y ∈ highSet G).card := by
  have fib (v : Fin n) (hv : v ∈ highSet G) :
      (markedHighPairs G).filter (fun p => p.1 = v) =
        ((markedNbrs G v).filter fun y => y ∈ highSet G).image (fun y => (v,y)) := by
    ext ⟨x,y⟩
    simp only [markedHighPairs,highPairs,mem_filter,mem_offDiag,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx,hy,hne⟩,hm⟩,rfl⟩
      exact ⟨y,⟨hm,hy⟩,rfl,rfl⟩
    · rintro ⟨z,⟨hm,hz⟩,rfl,rfl⟩
      have adj : G.Adj v z := (mem_filter.mp hm).2.1
      exact ⟨⟨⟨hv,hz,adj.ne⟩,hm⟩,rfl⟩
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := markedHighPairs G)
    (t := highSet G) (by
      intro p hp
      exact (mem_offDiag.mp (mem_filter.mp hp).1).1)]
  apply sum_congr rfl
  intro v hv
  rw [fib v hv,card_image_of_injective _ (by intro a b h; simpa using h)]

private theorem sharp_bare_symm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm,fun ⟨z,hz₁,hz₂⟩ => h.2 ⟨z,hz₂,hz₁⟩⟩

/-- Charge all common incidences only once and pay the second unit only
for those coming from a bare edge at the outsider. -/
theorem sharp_raw_point (v x : Fin n) :
    2 * contactB G v x + contactU G v x ≤
      2 * (rawBareCenters G v x).card + (rawMarkedCenters G v x).card +
        ((markedNbrs G v).filter fun y => Bare G y x).card := by
  let B := (G.neighborFinset v).filter (Bare G x)
  let U := contactUTarget G v x
  let Q := rawBareCenters G v x
  let M := rawMarkedCenters G v x
  let P := (markedNbrs G v).filter fun y => Bare G y x
  have sub : B ⊆ Q ∪ P := by
    intro y hy
    obtain ⟨hyv,hxy⟩ := mem_filter.mp hy
    by_cases hb : Bare G v y
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hb,hxy⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp hyv,hb⟩,sharp_bare_symm G hxy⟩)
  have sub' : B ∪ U ⊆ Q ∪ M := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · rcases mem_union.mp (sub h) with hq|hp
      · exact mem_union_left _ hq
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩)
    · obtain ⟨hy,z,hz,hyz⟩ := mem_filter.mp h
      obtain ⟨hvy,hxy⟩ := (mem_filter.mp hy).2
      have hnb := not_bare_of_common (mem_filter.mp hz).2.1 hyz.symm
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hvy,hnb⟩,hxy.symm⟩)
  have dis : Disjoint B U := by
    apply Finset.disjoint_left.mpr
    intro y hb hu
    exact contactU_incidence_not_bare G (mem_filter.mp hu).2 (mem_filter.mp hb).2
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 := (card_le_card sub').trans (card_union_le _ _)
  rw [card_union_of_disjoint dis] at h2
  change 2 * B.card + U.card ≤ 2 * Q.card + M.card + P.card
  omega

private theorem sharp_marked_vertex (hd : ∀ y, G.degree y ≤ 13) (v y : Fin n)
    (hy : y ∈ markedNbrs G v) :
    ((outsiderSet G v).filter (G.Adj y)).card +
      ((outsiderSet G v).filter (Bare G y)).card ≤
      16 + 6 * (if y ∈ highSet G then 1 else 0) := by
  obtain ⟨hvy,hnb⟩ := (mem_filter.mp hy).2
  have cap := marked_neighbour_outsider_cap G hvy hnb
  have e : ((outsiderSet G v).filter (G.Adj y)) =
      ((G.neighborFinset y).filter fun x => x ≠ v ∧ ¬ G.Adj v x) := by
    ext x
    simp only [outsiderSet,mem_filter,mem_univ,true_and,mem_neighborFinset]
    tauto
  rw [← e] at cap
  have sub := card_le_card (show (outsiderSet G v).filter (Bare G y) ⊆
      (outsiderSet G v).filter (G.Adj y) from
    fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩)
  have dy := hd y
  split
  · omega
  · next h =>
    have low : ¬ 6 ≤ bareDegree G y := fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)
    have small : ((outsiderSet G v).filter (Bare G y)).card ≤ bareDegree G y :=
      card_le_card (filter_subset_filter (Bare G y) (subset_univ _))
    omega

private theorem sharp_marked_root (hd : ∀ y, G.degree y ≤ 13) (v : Fin n) :
    (∑ x ∈ outsiderSet G v, ((rawMarkedCenters G v x).card +
      ((markedNbrs G v).filter fun y => Bare G y x).card)) ≤
      16 * (markedNbrs G v).card +
      6 * ((markedNbrs G v).filter fun y => y ∈ highSet G).card := by
  have swap (p : Fin n → Fin n → Prop) [DecidableRel p] :
      (∑ x ∈ outsiderSet G v, ((markedNbrs G v).filter fun y => p y x).card) =
        ∑ y ∈ markedNbrs G v, ((outsiderSet G v).filter (p y)).card := by
    simp_rw [card_filter]
    exact sum_comm
  unfold rawMarkedCenters
  rw [sum_add_distrib,swap G.Adj,swap (Bare G),← sum_add_distrib]
  refine (sum_le_sum (sharp_marked_vertex G hd v)).trans_eq ?_
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter]
  rw [Nat.mul_comm _ 16]

theorem sharp_high_raw (hd : ∀ y, G.degree y ≤ 13) :
    (∑ p ∈ clipPairs G (highSet G), (2 * contactB G p.1 p.2 + contactU G p.1 p.2)) ≤
      sharpHighBudget G 16 + 6 * (markedHighPairs G).card := by
  rw [clip_pairs_sum_eq_nested,card_markedHighPairs]
  refine (sum_le_sum (s := highSet G) (fun v _ => sum_le_sum
    (s := outsiderSet G v) (fun x _ => sharp_raw_point G v x))).trans ?_
  have hm := sum_le_sum (s := highSet G) (fun v _ => sharp_marked_root G hd v)
  simp only [sum_add_distrib,← mul_sum] at hm ⊢
  rw [raw_bare_exact]
  unfold sharpHighBudget highBareContacts
  omega

private theorem sharp_filter_bare (y : Fin n) :
    ((highSet G).filter fun v => Bare G v y).card = highBareContacts G y := by
  unfold highBareContacts
  congr 1
  ext v
  simp only [mem_filter]
  exact ⟨fun ⟨h,hb⟩ => ⟨h,sharp_bare_symm G hb⟩,fun ⟨h,hb⟩ => ⟨h,sharp_bare_symm G hb⟩⟩

theorem sharp_clip_basic (R : Finset (Fin n)) (hR : highSet G ⊆ R) :
    contactLambdaSum2 G R + contactW2 G + 4*(markedHighPairs G).card ≤
      (∑ p ∈ clipPairs G R, (2 * contactB G p.1 p.2 + contactU G p.1 p.2)) +
        4*contactPairBudget G := by
  have clip := clip_actual_pairs G R (highSet G)
  rw [clip_deduct_sum_eq G R (highSet G) hR,clip_affected_high_eq G R hR] at clip
  simp_rw [sharp_filter_bare] at clip
  have pairs := high_pair_partition G
  unfold contactLambdaSum2 contactW2
  omega

theorem sharp_clipped_budgets {s : Nat} (X : ∀ v, SharedRoot G v s)
    (hd : ∀ v, G.degree v ≤ 13) :
    (contactLambdaSum2 G univ + contactW2 G + 4*(markedHighPairs G).card ≤
      contactAllBudget2 G (fun v => (X v).link) + 4*contactPairBudget G) ∧
    (contactLambdaSum2 G (highSet G) + contactW2 G ≤
      sharpHighBudget G 16 + 4*contactPairBudget G + 2*(markedHighPairs G).card) := by
  constructor
  · exact (sharp_clip_basic G univ (subset_univ _)).trans (Nat.add_le_add_right
      (raw_all_le G (fun v => (X v).link)
        (fun v => (X v).tri.comap (X v).iso.toCopy.isContained) (fun v => (X v).extendsG)) _)
  · have clip := sharp_clip_basic G (highSet G) (fun _ h => h)
    have raw := sharp_high_raw G hd
    omega

#print axioms high_pair_partition
#print axioms card_markedHighPairs
#print axioms sharp_raw_point
#print axioms sharp_high_raw
#print axioms sharp_clip_basic
#print axioms sharp_clipped_budgets

end Erdos151.Order67.G11
