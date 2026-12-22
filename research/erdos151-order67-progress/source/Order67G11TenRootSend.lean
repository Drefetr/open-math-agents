import Order67G11TenRootPlate
import Order67G11TripleAccount

/-! A high neighbour with five or more low bare neighbours
must reach at least one low outsider with multiple contacts. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x : Fin 67}

private theorem low_count_out (hc : highCount G = 26) (bh : 6 ≤ bareDegree G x)
    (d : G.degree x = 10) :
    31 + highBareContacts G x ≤ (outsiderSet G x \ highSet G).card := by
  let T := (highSet G).filter (Bare G x)
  have ha : x ∉ T := fun h => (mem_filter.mp h).2.1.ne rfl
  have dis : Disjoint (insert x T) (outsiderSet G x ∩ highSet G) := by
    apply Finset.disjoint_left.mpr
    intro z hz ho
    obtain ⟨_,ne,no⟩ := mem_filter.mp (mem_inter.mp ho).1
    exact (mem_insert.mp hz).elim ne fun h => no (mem_filter.mp h).2.1
  have top : ((insert x T) ∪ (outsiderSet G x ∩ highSet G)).card ≤ 26 := by
    rw [← hc]
    exact card_le_card (union_subset (insert_subset (mem_filter.mpr ⟨mem_univ _,bh⟩)
      (filter_subset _ _)) inter_subset_right)
  rw [card_union_of_disjoint dis,card_insert_of_notMem ha] at top
  have num : (outsiderSet G x).card = 56 := by
    rw [← cover_outsiders_eq_outsiderSet,coverOutsiders_card,d]
  have := card_sdiff_add_card_inter (outsiderSet G x) (highSet G)
  change 31 + T.card ≤ _
  omega

private theorem low_at (pure : G.degree x = bareDegree G x)
    (bh : 6 ≤ bareDegree G x) (y) (hy : y ∈ S G x) :
    ((outsiderSet G x \ highSet G).filter (Bare G y)).card =
      bareDegree G y - highBareContacts G y := by
  have split : (outsiderSet G x \ highSet G).filter (Bare G y) =
      (univ.filter (Bare G y)) \ ((highSet G).filter (Bare G y)) := by
    ext u
    simp only [mem_filter,mem_sdiff,mem_univ,true_and]
    constructor
    · exact fun h => ⟨h.2,fun f => h.1.2 f.1⟩
    rintro ⟨e,no⟩
    have low : u ∉ highSet G := fun high => no ⟨high,e⟩
    have ne : u ≠ x := fun eq => low (eq.symm ▸ (mem_filter.mpr ⟨mem_univ _,bh⟩ : x ∈ highSet G))
    exact ⟨⟨mem_filter.mpr ⟨mem_univ _,ne,fun xu => (spoke pure hy).2 ⟨u,xu.symm,e.1.symm⟩⟩,low⟩,e⟩
  rw [split,card_sdiff_of_subset (filter_subset_filter _ (subset_univ _))]
  rfl

private theorem multi_incidence (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (A : Finset (Fin 67)) (sub : A ⊆ S G x)
    (rich : ∀ y ∈ A, 5 ≤ bareDegree G y - highBareContacts G y) :
    2 * (outsiderSet G x \ highSet G).card + A.card ≤
      2*(∑ y ∈ S G x, (bareDegree G y-highBareContacts G y)) + 2*(Z G x).card := by
  let U := outsiderSet G x \ highSet G
  let T := U.filter (fun v => 2 ≤ ((S G x).filter (fun y => Bare G y v)).card)
  have bh : 6 ≤ bareDegree G x := by omega
  have seek (y) (hy : y ∈ A) : 1 ≤ (T.filter (Bare G y)).card := by
    by_contra! no
    have u : U.filter (Bare G y) ⊆ P G x y := by
      intro v hv
      obtain ⟨vu,b⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨(mem_sdiff.mp vu).1,b,fun a ha f => ?_⟩
      by_contra ne
      apply no.not_ge
      apply card_pos.mpr
      refine ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨vu,?_⟩,b⟩⟩
      rw [← card_eq_two.mpr ⟨a,y,ne,rfl⟩]
      exact card_le_card (insert_subset (mem_filter.mpr ⟨ha,f⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨sub hy,b⟩)))
    have p := (card_le_card u).trans (card_P pure cap (sub hy))
    unfold U at p
    rw [low_at pure bh y (sub hy),r,d] at p
    have := rich y hy
    omega
  have lower : A.card ≤ ∑ v ∈ T, ((S G x).filter (fun y => Bare G y v)).card := by
    have n := sum_le_sum seek
    rw [sum_const,smul_eq_mul,mul_one] at n
    apply (n.trans (sum_le_sum_of_subset sub)).trans
    simp only [card_filter]
    rw [sum_comm]
  let f := fun v => ((S G x).filter (fun y => Bare G y v)).card
  have each (v) (hv : v ∈ U) :
      2 + (if 2 ≤ f v then f v else 0) ≤ 2*f v + (if v ∈ Z G x then 2 else 0) := by
    by_cases e : f v = 0
    · have z : v ∈ Z G x := by
        refine mem_filter.mpr ⟨(mem_sdiff.mp hv).1,fun y hy b => ?_⟩
        exact (Nat.not_lt.mpr e.le) (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,b⟩⟩)
      rw [if_pos z]
      split <;> omega
    split_ifs <;> omega
  have tot := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_add_distrib,← mul_sum,← sum_filter,
    sum_const,smul_eq_mul] at tot
  have eq : (∑ v ∈ U, f v) = ∑ y ∈ S G x, (bareDegree G y-highBareContacts G y) := by
    calc
      _ = ∑ y ∈ S G x, (U.filter (Bare G y)).card := by
        simp only [f,card_filter]
        rw [sum_comm]
      _ = _ := sum_congr rfl (low_at pure bh)
  rw [eq] at tot
  have bound : (U.filter (· ∈ Z G x)).card ≤ (Z G x).card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  change A.card ≤ ∑ v ∈ U.filter (fun v => 2 ≤ f v), f v at lower
  change 2*U.card + _ ≤ _
  omega

theorem transfer_rich_bound (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (hc : highCount G = 26) (X : ∀ v, Generalisation12.Luna.SharedRoot G v 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (tiny : (∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z)) < 23)
    (below : Triple.clipped G X x < 130) :
    ∀ y ∈ S G x, bareDegree G y - highBareContacts G y + 1 ≤ highBareContacts G x := by
  have fee : (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x + Triple.debit G x ≤
      Triple.clipped G X x := by
    rw [← cover_outsiders_eq_outsiderSet]
    exact TwentyFour.Clip.mixed_clipped_remaining G X hc.le x
  have raw := below
  have bh : 6 ≤ bareDegree G x := by omega
  have eq : univ.filter (Bare G x) = S G x := by
    ext y
    exact ⟨fun h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1,
      fun h => mem_filter.mpr ⟨mem_univ _,spoke pure h⟩⟩
  unfold Triple.clipped at below
  simp only [if_pos bh,if_neg (Nat.not_lt.mpr bh),eq,Nat.sub_zero] at below
  have num := low_count_out hc bh d
  intro y hy
  have bound : (Z G x).card + (P G x y).card ≤ 16 := by
    have c := card_P pure cap hy
    unfold r at c
    by_contra! bad
    refine tiny.not_ge (with_full_short (g:=8) (by decide) h4 cap pure d (by omega) ?_ (by omega))
    intro n
    refine ⟨rfl,card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,?_⟩⟩⟩
    unfold m r
    omega
  let U := outsiderSet G x \ highSet G
  let B := fun u => (S G x).filter (fun i => Bare G i u)
  have each (u) (hu : u ∈ U) :
      1 + (if Bare G y u then 1 else 0) ≤
        (B u).card + (if u ∈ Z G x then 1 else 0) + (if u ∈ P G x y then 1 else 0) := by
    by_cases e : Bare G y u
    · have pos : 0 < (B u).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩⟩
      by_cases p : u ∈ P G x y
      · rw [if_pos p]; split_ifs <;> omega
      have two : 2 ≤ (B u).card := by
        by_contra! one
        apply p
        refine mem_filter.mpr ⟨(mem_sdiff.mp hu).1,e,fun a ha f => ?_⟩
        by_contra ne
        have := card_le_card (show ({a,y} : Finset (Fin 67)) ⊆ B u from
          insert_subset (mem_filter.mpr ⟨ha,f⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,e⟩)))
        rw [card_eq_two.mpr ⟨a,y,ne,rfl⟩] at this
        omega
      split_ifs <;> omega
    rw [if_neg e]
    by_cases z : u ∈ Z G x
    · rw [if_pos z]; omega
    have pos : 0 < (B u).card := by
      by_contra! none
      exact z (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,fun i hi f =>
        none.not_gt (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,f⟩⟩)⟩)
    omega
  have tot := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at tot
  have val : ∑ u ∈ U, (B u).card = ∑ i ∈ S G x, (bareDegree G i - highBareContacts G i) := by
    calc
      _ = ∑ i ∈ S G x, (U.filter (Bare G i)).card := by
        simp only [B,card_filter]
        rw [sum_comm]
      _ = _ := sum_congr rfl (low_at pure bh)
  have zi := card_le_card (show U.filter (· ∈ Z G x) ⊆ Z G x from fun _ h => (mem_filter.mp h).2)
  have pi := card_le_card (show U.filter (· ∈ P G x y) ⊆ P G x y from fun _ h => (mem_filter.mp h).2)
  have yy : (U.filter (Bare G y)).card = bareDegree G y - highBareContacts G y := low_at pure bh y hy
  change 31 + highBareContacts G x ≤ U.card at num
  change U.card + (U.filter (Bare G y)).card ≤ _ at tot
  rw [← yy]
  rw [← val] at below
  have t0 : 4*(26 - 1 - highBareContacts G x) + 2*(∑ u ∈ U, (B u).card) < 130 :=
    lt_of_le_of_lt (Nat.le_add_right _ _) below
  have t1 : (∑ u ∈ U, (B u).card) ≤ 14 + 2*highBareContacts G x := by omega
  omega

theorem transfer_130_six (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (hc : highCount G = 26) (X : ∀ v, Generalisation12.Luna.SharedRoot G v 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (tiny : (∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z)) < 23)
    (t : highBareContacts G x ≤ 6) (below : Triple.clipped G X x < 130) :
    4 ≤ highBareContacts G x ∧ (((highSet G).filter (Bare G x)).filter
      (fun y => 5 ≤ bareDegree G y - highBareContacts G y)).card ≤ 2 * (highBareContacts G x - 4) := by
  have fee : (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x + Triple.debit G x ≤
      Triple.clipped G X x := by
    rw [← cover_outsiders_eq_outsiderSet]
    exact TwentyFour.Clip.mixed_clipped_remaining G X hc.le x
  have n : (Z G x).card ≤ 13 := by
    by_contra! lo
    exact tiny.not_ge (fourteen_short (g:=8) (by decide) h4 cap pure d lo (by omega))
  have bh : 6 ≤ bareDegree G x := by omega
  have eq : univ.filter (Bare G x) = S G x := by
    ext y
    exact ⟨fun h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1,
      fun h => mem_filter.mpr ⟨mem_univ _,spoke pure h⟩⟩
  unfold Triple.clipped at below
  simp only [if_pos bh,if_neg (Nat.not_lt.mpr bh),eq,Nat.sub_zero] at below
  have := low_count_out hc bh d
  have inc := multi_incidence cap pure d (((highSet G).filter (Bare G x)).filter
    (fun y => 5 ≤ bareDegree G y - highBareContacts G y))
    (fun _ hy => (G.mem_neighborFinset _ _).mpr (mem_filter.mp (mem_filter.mp hy).1).2.1)
    (fun _ hy => (mem_filter.mp hy).2)
  omega

#print axioms transfer_rich_bound
#print axioms transfer_130_six
theorem transfer_130 (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (hc : highCount G = 26) (X : ∀ v, Generalisation12.Luna.SharedRoot G v 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (tiny : (∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z)) < 23)
    (t : highBareContacts G x ≤ 5) (below : Triple.clipped G X x < 130) :
    4 ≤ highBareContacts G x ∧ (((highSet G).filter (Bare G x)).filter
      (fun y => 5 ≤ bareDegree G y - highBareContacts G y)).card ≤ 2 * (highBareContacts G x - 4) :=
  transfer_130_six h4 cap hc X pure d tiny (by omega) below

theorem transfer_128_rich (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (hc : highCount G = 26) (X : ∀ v, Generalisation12.Luna.SharedRoot G v 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (tiny : (∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z)) < 29)
    (t : highBareContacts G x ≤ 6) (below : Triple.clipped G X x < 128) :
    5 ≤ highBareContacts G x ∧ (((highSet G).filter (Bare G x)).filter
      (fun y => 5 ≤ bareDegree G y - highBareContacts G y)).card ≤ 2 * (highBareContacts G x - 5) := by
  have fee : (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x + Triple.debit G x ≤
      Triple.clipped G X x := by
    rw [← cover_outsiders_eq_outsiderSet]
    exact TwentyFour.Clip.mixed_clipped_remaining G X hc.le x
  have n : (Z G x).card ≤ 13 := by
    by_contra! lo
    exact tiny.not_ge (fourteen_short (g:=9) (by decide) h4 cap pure d lo (by omega))
  have bh : 6 ≤ bareDegree G x := by omega
  have eq : univ.filter (Bare G x) = S G x := by
    ext y
    exact ⟨fun h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1,
      fun h => mem_filter.mpr ⟨mem_univ _,spoke pure h⟩⟩
  unfold Triple.clipped at below
  simp only [if_pos bh,if_neg (Nat.not_lt.mpr bh),eq,Nat.sub_zero] at below
  have := low_count_out hc bh d
  have inc := multi_incidence cap pure d (((highSet G).filter (Bare G x)).filter
    (fun y => 5 ≤ bareDegree G y - highBareContacts G y))
    (fun _ hy => (G.mem_neighborFinset _ _).mpr (mem_filter.mp (mem_filter.mp hy).1).2.1)
    (fun _ hy => (mem_filter.mp hy).2)
  omega

#print axioms transfer_128_rich
end Erdos151.Order67.G11.PureAnchor.Ten
